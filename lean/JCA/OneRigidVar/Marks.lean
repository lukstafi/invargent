import JCA.OneRigidVar.Shared

/- A lower bound over one constant. Read the right spine as a list of
   marks, with each mark encoded by the left depth of its left sibling.
   Requiring all n marks forces at least 2^n reachable states. -/
namespace JCA.OneRigidVar.Marks
open Chains TreeTest

abbrev T := Data Unit

def seen (i : Nat) : T → Prop
  | .leaf _ => False
  | .fork l r => depth l = i ∨ seen i r

def Full (n : Nat) (t : T) := ∀ i : Fin n, seen i.val t

def numeral : Nat → T
  | 0 => .leaf ()
  | n+1 => .fork (numeral n) (.leaf ())

theorem depth_numeral (n : Nat) : depth (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral,depth,ih]

variable {n : Nat}

def prefixMarks : List (Fin n) → T → T
  | [], t => t
  | i :: xs, t => .fork (numeral i.val) (prefixMarks xs t)

theorem seen_prefix (xs : List (Fin n)) (t : T) (i : Fin n) :
    seen i.val (prefixMarks xs t) ↔ i ∈ xs ∨ seen i.val t := by
  induction xs with
  | nil => simp [prefixMarks]
  | cons j xs ih =>
    rw [prefixMarks,seen,depth_numeral,ih,List.mem_cons,Fin.ext_iff,or_assoc,eq_comm]

def mask (f : Fin n → Bool) := (List.finRange n).filter f

theorem mem_mask (f : Fin n → Bool) (i : Fin n) : i ∈ mask f ↔ f i := by
  rw [mask,List.mem_filter]
  exact and_iff_right (List.mem_ofFn.mpr ⟨i,rfl⟩)

def except (i : Fin n) := mask (fun j => decide (i ≠ j))

/-- Prefixing every mark except i asks precisely whether i already occurred. -/
theorem recover (i : Fin n) (f : Fin n → Bool) :
    Full n (prefixMarks (except i) (prefixMarks (mask f) (.leaf ()))) ↔ f i := by
  unfold Full except
  simp only [seen_prefix,mem_mask,seen,or_false,decide_eq_true_eq]
  constructor
  · intro h
    exact (h i).resolve_left (fun e => e rfl)
  · intro h j
    by_cases e : i = j
    · exact .inr (e ▸ h)
    · exact .inl e

variable {S : Type}

/-- Count distinct outputs by splitting a cover on the first bit. -/
theorem count (xs : List S) (observe : Fin n → S → Bool)
    (h : ∀ f : Fin n → Bool, ∃ s ∈ xs, ∀ i, observe i s = f i) :
    2^n ≤ xs.length := by
  induction n generalizing xs with
  | zero =>
    obtain ⟨s,m,_⟩ := h (fun _ => false)
    exact List.length_pos_of_mem m
  | succ n ih =>
    have half (b : Bool) : 2^n ≤ (xs.filter (fun s => decide (observe 0 s = b))).length := by
      apply ih _ (fun i => observe i.succ)
      intro f
      let g : Fin (n+1) → Bool := Fin.cases b f
      obtain ⟨s,m,e⟩ := h g
      exact ⟨s,List.mem_filter.mpr ⟨m,decide_eq_true (by simpa [g] using e 0)⟩,
        fun i => by simpa [g] using e i.succ⟩
    have a := half true
    have b := half false
    have len := (List.filter_append_perm (fun s => observe 0 s) xs).length_eq
    rw [List.length_append] at len
    simp only [Bool.decide_eq_true,Bool.decide_eq_false] at a b
    rw [Nat.pow_succ]
    omega

def scan (M : Machine Unit S) : List (Fin n) → S → S
  | [], s => s
  | i :: xs, s => M.fork (M.eval (numeral i.val)) (scan M xs s)

theorem scan_eval (M : Machine Unit S) (xs : List (Fin n)) (t : T) :
    scan M xs (M.eval t) = M.eval (prefixMarks xs t) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [scan,ih]; rfl

theorem lower (L : Recognizer Unit) {k : Nat} (small : L.Covered k)
    (spec : ∀ t, L.accepts t ↔ Full n t) : 2^n ≤ k := by
  obtain ⟨xs,len,cover⟩ := small
  apply Nat.le_trans _ len
  apply count xs (fun i : Fin n => fun s => L.accept (scan L.machine (except i) s))
  intro f
  let t := prefixMarks (mask f) (.leaf ())
  refine ⟨_,cover t,fun i => ?_⟩
  rw [scan_eval]
  exact Bool.eq_iff_iff.mpr ((spec _).trans (recover i f))

theorem goal_lower (G : Goal Unit Unit) {k : Nat} (B : G.Input k)
    (spec : ∀ t, G.Holds (fun _ => t) ↔ Full n t) : 2^n ≤ 2*k+1 := by
  let c : Binary.Cover Unit := ⟨[()],by simp⟩
  exact lower _ (goal_covered B c ()) (fun t =>
    (goal_iff c () G.rules G.lhs G.rhs t).trans (spec t))

end JCA.OneRigidVar.Marks
