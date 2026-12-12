import JCA.Thesis.Candidate

/- Dovetail the finite component calls with the enumeration of written
   candidates. A negative call need never terminate. -/
namespace JCA.Thesis

variable {S K I : Type} {F : Signature S K} {L : Language S} {V : S → Type}

/-- At round n the component may report whether it emitted an answer
    during that round. A positive report is permanent evidence. -/
abbrev Probe (L : Language S) := (s : S) → Query L s → Nat → Bool

def Probe.Exact (p : Probe L) (M : Model L V) :=
  ∀ s q, (∃ n, p s q n) ↔ q.Positive M

def Probe.seen (p : Probe L) (n : Nat) (s : S) (q : Query L s) :=
  (List.range (n+1)).any (p s q)

theorem Probe.seen_iff {p : Probe L} {s : S} {q : Query L s} {n : Nat} :
    p.seen n s q ↔ ∃ k, k ≤ n ∧ p s q k := by
  simp [seen,List.any_eq_true,Nat.lt_succ_iff]

theorem Probe.seen_mono {p : Probe L} {s : S} {q : Query L s} {n m : Nat} (le : n ≤ m)
    (h : p.seen n s q) : p.seen m s q := by
  obtain ⟨k,hk,ok⟩ := seen_iff.mp h
  exact seen_iff.mpr ⟨k,Nat.le_trans hk le,ok⟩

private theorem together {A : Type _} {P : A → Nat → Prop} {xs : List A}
    (mono : ∀ a n m, n ≤ m → P a n → P a m)
    (each : ∀ a ∈ xs, ∃ n, P a n) : ∃ n, ∀ a ∈ xs, P a n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,hn⟩ := each a (by simp)
    obtain ⟨m,hm⟩ := ih (fun b mem => each b (List.mem_cons.mpr (.inr mem)))
    refine ⟨max n m,?_⟩
    intro b mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact mono _ n _ (Nat.le_max_left _ _) hn
    · exact mono b m _ (Nat.le_max_right _ _) (hm b h)

namespace Probe

variable (p : Probe L) (sorts : List S) {M : Model L V}

def batch (n : Nat) : Option (Batch L) → Bool
  | none => false
  | some b => sorts.all fun s => p.seen n s (b s)

def ready (n : Nat) (xs : Checks L) := xs.all (p.batch sorts n)

theorem batch_mono {n m : Nat} (le : n ≤ m) (b : Option (Batch L))
    (h : p.batch sorts n b) : p.batch sorts m b := by
  cases b with
  | none => contradiction
  | some =>
    exact List.all_eq_true.mpr (fun s hs => seen_mono le (List.all_eq_true.mp h s hs))

theorem ready_mono {n m : Nat} (le : n ≤ m) (xs : Checks L)
    (h : p.ready sorts n xs) : p.ready sorts m xs :=
  List.all_eq_true.mpr (fun b hb => p.batch_mono sorts le b (List.all_eq_true.mp h b hb))

theorem batch_iff (allSorts : ∀ s, s ∈ sorts) (exactProbe : p.Exact M)
    (b : Option (Batch L)) : (∃ n, p.batch sorts n b) ↔ Accepted M b := by
  cases b with
  | none => simp [batch,Accepted]
  | some b =>
    constructor
    · rintro ⟨n,h⟩ s
      obtain ⟨k,_,ok⟩ := seen_iff.mp (List.all_eq_true.mp h s (allSorts s))
      exact (exactProbe s (b s)).mp ⟨k,ok⟩
    · intro positive
      have each (s : S) (_ : s ∈ sorts) : ∃ n, p.seen n s (b s) := by
        obtain ⟨k,h⟩ := (exactProbe s (b s)).mpr (positive s)
        exact ⟨k,seen_iff.mpr ⟨k,Nat.le_refl _,h⟩⟩
      obtain ⟨n,h⟩ := together (P := fun s n => p.seen n s (b s))
        (fun _ _ _ le => seen_mono le) each
      exact ⟨n,List.all_eq_true.mpr h⟩

theorem ready_iff (allSorts : ∀ s, s ∈ sorts) (exactProbe : p.Exact M)
    (xs : Checks L) : (∃ n, p.ready sorts n xs) ↔ xs.Pass M := by
  constructor
  · rintro ⟨n,h⟩ b mem
    exact (p.batch_iff sorts allSorts exactProbe b).mp ⟨n,List.all_eq_true.mp h b mem⟩
  · intro pass
    obtain ⟨n,h⟩ := together (P := fun b n => p.batch sorts n b)
      (fun b _ _ le => p.batch_mono sorts le b)
      (fun b mem => (p.batch_iff sorts allSorts exactProbe b).mpr (pass b mem))
    exact ⟨n,List.all_eq_true.mpr h⟩

end Probe

/-- A finite naming context. Different indices can represent successive
    finite extensions of one problem by fresh names. -/
structure Context (F : Signature S K) (L : Language S) where
  X : Type
  Y : S → Type
  policy : Policy F L X Y
  branches : Branches F L X Y

namespace Search

variable (jobs : I → Context F L)

abbrev Written := (i : I) × Formula F L (jobs i).X (jobs i).Y
abbrev Guess := (i : I) × Formula F L (jobs i).X (jobs i).Y × Witness F L (jobs i).X (jobs i).Y

def erase (g : Guess jobs) : Written jobs := ⟨g.1,g.2.1⟩

def Answer (M : Model L V) (a : Written jobs) :=
  (jobs a.1).policy.Answer M (jobs a.1).branches a.2

variable [DecidableEq S] [DecidableEq K] (p : Probe L) {M : Model L V}

def keep (n : Nat) (g : Guess jobs) : Bool :=
  let c := jobs g.1
  letI := c.policy.validity.q.types.decEq
  p.ready c.policy.sorts n (c.policy.compile c.branches g.2.1 g.2.2)

variable (source : Nat → List (Guess jobs))

def stage (n : Nat) : List (Written jobs) :=
  (((List.range (n+1)).flatMap source).filter (keep jobs p n)).map (erase jobs)

theorem keep_iff (many : Ty.Diverse F V) (init : ∀ s, V s) (exactProbe : p.Exact M)
    (g : Guess jobs) :
    (∃ n, keep jobs p n g) ↔
      (jobs g.1).policy.Admissible M (jobs g.1).branches g.2.1 g.2.2 := by
  let c := jobs g.1
  letI := c.policy.validity.q.types.decEq
  exact (p.ready_iff c.policy.sorts c.policy.allSorts exactProbe _).trans
    (c.policy.compile_iff M c.branches g.2.1 g.2.2 many init)

/-- Theorem 4.5R for the exhaustive stream. Coverage is exact on
    presentations, including the choice of written redundant conjuncts. -/
theorem exhaustive (many : Ty.Diverse F V) (init : ∀ s, V s) (exactProbe : p.Exact M)
    (covers : ∀ g, ∃ k, g ∈ source k) (a : Written jobs) :
    (∃ n, a ∈ stage jobs p source n) ↔ Answer jobs M a := by
  constructor
  · rintro ⟨n,mem⟩
    obtain ⟨g,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨g.2.2,(keep_iff jobs p many init exactProbe g).mp
      ⟨n,(List.mem_filter.mp h).2⟩⟩
  · rintro ⟨w,ok⟩
    let g : Guess jobs := ⟨a.1,a.2,w⟩
    obtain ⟨k,mem⟩ := covers g
    obtain ⟨n,h⟩ := (keep_iff jobs p many init exactProbe g).mpr ok
    refine ⟨max k n,List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩⟩
    · exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),mem⟩
    · exact p.ready_mono _ (Nat.le_max_right k n) _ h

end Search
end JCA.Thesis
