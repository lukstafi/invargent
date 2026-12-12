import InvarGenT.Multi.Chain
import InvarGenT.Multi.Solve

/- A family with nested scopes. Each witness can see one more name.
   The only upper bound is on the last witness. -/
namespace InvarGenT.Lattice.Multi.Prefixes
open Chain

def term : Nat → Tree plain
  | 0 => .bot
  | 1 => .name (key 0)
  | k+2 => .join (term (k+1)) (.name (key (k+1)))

def keys (i : Nat) := (List.range i).map key

theorem key_in (i j : Nat) : key j ∈ keys i ↔ j < i := by
  simp [keys,key]
  exact ⟨fun ⟨_,_,_⟩ => by omega,fun h => ⟨j,h,rfl⟩⟩

theorem keys_mono {i j : Nat} (h : i ≤ j) {y : Name} (m : y ∈ keys i) : y ∈ keys j := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
  exact (key_in ..).mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hk) h)

theorem reads (i : Nat) : (term i).reads = keys i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [term,Tree.reads,ih,Tree.reads]
      unfold keys
      rw [List.range_succ (n := i+1),List.map_append]
      rfl

theorem next (v : Point plain) (i : Nat) :
    v.val (term (i+1)) = (v.val (term i) || v.env (key i)) := by
  cases i <;> rfl

theorem truth (v : Point plain) (i : Nat) :
    v.val (term i) ↔ ∃ j < i, v.env (key j) := by
  induction i with
  | zero => exact ⟨fun h => by contradiction,fun ⟨_,h,_⟩ => by omega⟩
  | succ i ih =>
    rw [next,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,h,yes⟩|yes)
      · exact ⟨j,by omega,yes⟩
      · exact ⟨i,by omega,yes⟩
    · rintro ⟨j,h,yes⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
      · exact .inr yes
      · exact .inl ⟨j,lt,yes⟩

def feed (i : Nat) : Edge plain :=
  ⟨.join (.name (out i)) (.name (key i)),.name (out (i+1))⟩

def task (n : Nat) : Task plain :=
  ⟨[],⟨.name (out n),term n⟩ :: (List.range n).map feed,
    (List.range (n+1)).map out,fun x => keys (x / 2)⟩

theorem pub (n i : Nat) : key i ∉ (task n).hidden := input (n+1) i

theorem hid {n i : Nat} (le : i ≤ n) : out i ∈ (task n).hidden :=
  (output (n+1) i).mpr (Nat.lt_succ_of_le le)

theorem available (n i : Nat) : (task n).available (out i) = keys i := by
  have eq : out i / 2 = i := by unfold out; omega
  simp only [Task.available,show (task n).scope (out i) = keys i by simp [task,eq]]
  apply List.filter_eq_self.mpr
  intro x m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact decide_eq_true (pub n j)

theorem direct (n : Nat) : (task n).Pure .low := by
  intro e m
  rcases List.mem_cons.mp m with rfl | rest
  · left
    intro y hit
    rw [Direction.head,reads] at hit
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    exact pub _ _
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp rest
  have lt := List.mem_range.mp mi
  refine .inr ⟨_,hid lt,rfl,?_⟩
  intro y hit
  simp [Direction.body,feed,Tree.reads] at hit
  rcases hit with rfl | rfl
  · rw [if_pos (hid (Nat.le_of_lt lt)),available,available]
    exact fun _ h => keys_mono (Nat.le_succ _) h
  · rw [if_neg (pub n i),available,key_in]
    exact Nat.lt_succ_self _

def tuple (n : Nat) : Terms plain := fun x => term (min (x/2) n)

theorem at_out {i n : Nat} (le : i ≤ n) : tuple n (out i) = term i := by
  rw [tuple,show out i / 2 = i by unfold out; omega,Nat.min_eq_left le]

variable {n : Nat} {r : Reading} {t : Terms plain}

theorem works_iff :
    (task n).Works r t ↔ ∀ v : Point plain,
      (v.val (t (out n)) → v.val (term n)) ∧ ∀ i < n,
        v.val (t (out i)) ∨ v.env (key i) → v.val (t (out (i+1))) := by
  have feed_ok (i : Nat) (lt : i < n) (v : Point plain) :
      (feed i).holds ((task n).fill v t).atBit ((task n).fill v t).env ↔
        (v.val (t (out i)) ∨ v.env (key i) → v.val (t (out (i+1)))) := by
    let f := ((task n).fill v t).env
    change ((f (out i) || f (key i)) = true → f (out (i+1))) ↔ _
    simp only [f,Task.fill,Task.write,if_pos (hid lt),if_pos (hid (Nat.le_of_lt lt)),
      if_neg (pub n i),Bool.or_eq_true]
  have upper (v : Point plain) :
      ((task n).fill v t).val (term n) = v.val (term n) := by
    have same : Point.Same (keys n) ((task n).fill v t) v := by
      refine ⟨rfl,fun _ m => ?_⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact if_neg (pub _ _)
    exact same.agree _ (fun _ m => (reads n) ▸ m)
  rw [← (task n).local_iff r.live_nil]
  unfold Task.Local
  apply forall_congr'
  intro v
  rw [imp_iff_right (show v.satisfies (task n).pre by simp [task,Point.satisfies,Satisfies])]
  change ((task n).fill v t).satisfies
    (⟨.name (out n),term n⟩ :: (List.range n).map feed) ↔ _
  rw [Point.satisfies,Satisfies,List.forall_mem_cons,List.forall_mem_map]
  apply and_congr
  · change (((task n).fill v t).env (out n) → ((task n).fill v t).val (term n)) ↔ _
    rw [upper,show ((task n).fill v t).env (out n) = v.val (t (out n)) from
      if_pos (hid (Nat.le_refl n))]
  · simp only [List.mem_range]
    exact forall_congr' fun i => forall_congr' fun lt => feed_ok i lt v

theorem solution (n : Nat) (r : Reading) : (task n).Solution r (tuple n) := by
  constructor
  · intro x hx
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
    rw [at_out (Nat.le_of_lt_succ (List.mem_range.mp m)),available]
    exact fun _ h => (reads i) ▸ h
  · apply works_iff.mpr
    intro v
    refine ⟨by rw [at_out (Nat.le_refl n)]; exact id,?_⟩
    intro i lt
    rw [at_out lt,at_out (Nat.le_of_lt lt),next,Bool.or_eq_true]
    exact id

/-- The public upper bound plus the scope of hᵢ gives a separate
    upper bound at every stage. Switch off the later inputs to see it. -/
theorem forced (ok : (task n).Solution r t) (v : Point plain) {i : Nat} (le : i ≤ n) :
    v.val (t (out i)) ↔ v.val (term i) := by
  have laws := works_iff.mp ok.2
  constructor
  · intro yes
    let w : Point plain := ⟨v.w,fun x => decide (x ∈ keys i) && v.env x⟩
    have same : Point.Same ((task n).available (out i)) w v := by
      rw [available]
      exact ⟨rfl,fun x m => by simp [w,m]⟩
    have at_i : w.val (t (out i)) := by
      rw [same.agree _ (ok.1 _ (hid le))]
      exact yes
    have up (j : Nat) (bound : j ≤ n) (ij : i ≤ j) : w.val (t (out j)) := by
      induction ij with
      | refl => exact at_i
      | step _ ih => exact (laws w).2 _ bound (.inl (ih (by omega)))
    obtain ⟨j,_,hit⟩ := (truth w n).mp ((laws w).1 (up n (Nat.le_refl _) le))
    obtain ⟨seen,bit⟩ := Bool.and_eq_true_iff.mp hit
    exact (truth ..).mpr ⟨j,(key_in ..).mp (of_decide_eq_true seen),bit⟩
  · induction i with
    | zero => exact fun h => by contradiction
    | succ i ih =>
      rw [next,Bool.or_eq_true]
      exact fun h => (laws v).2 _ le (h.imp_left (ih (by omega)))

end InvarGenT.Lattice.Multi.Prefixes
