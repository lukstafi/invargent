import JCA.TreeTest.Base

/- A round stores one witness per entry in the cover of the state space.
   The state tag avoids reinterpreting a whole tree at each lookup.
   The witness itself uses only the original constants. -/
namespace JCA.TreeTest.Machine
open Chains

variable {C S : Type} (M : Machine C S)

abbrev Table (C S : Type) := List (S × Data C)

def Known (xs : Table C S) (s : S) := ∃ t, (s,t) ∈ xs

def Valid (xs : Table C S) := ∀ e ∈ xs, M.eval e.2 = e.1

def combine (l r : S × Data C) : S × Data C :=
  (M.fork l.1 r.1, .fork l.2 r.2)

def candidates (xs : Table C S) : Table C S :=
  M.constants.items.map (fun c => (M.leaf c, .leaf c)) ++
  xs.flatMap fun l => xs.map (M.combine l)

theorem mem_candidates (xs : Table C S) (e : S × Data C) :
    e ∈ M.candidates xs ↔
    (∃ c, (M.leaf c, Data.leaf c) = e) ∨
      ∃ l ∈ xs, ∃ r ∈ xs, M.combine l r = e := by
  simp [candidates,M.constants.complete]

theorem known_candidates (xs : Table C S) (s : S) :
    Known (M.candidates xs) s ↔
    (∃ c, M.leaf c = s) ∨ ∃ l, Known xs l ∧ ∃ r, Known xs r ∧ M.fork l r = s := by
  constructor
  · rintro ⟨t,h⟩
    rcases (M.mem_candidates ..).mp h with ⟨c,hc⟩|⟨l,hl,r,hr,hf⟩
    · exact .inl ⟨c,congrArg Prod.fst hc⟩
    · exact .inr ⟨l.1,⟨l.2,hl⟩,r.1,⟨r.2,hr⟩,congrArg Prod.fst hf⟩
  · rintro (⟨c,rfl⟩|⟨l,⟨u,hu⟩,r,⟨v,hv⟩,rfl⟩)
    · exact ⟨.leaf c,(M.mem_candidates ..).mpr (.inl ⟨c,rfl⟩)⟩
    · exact ⟨.fork u v,(M.mem_candidates ..).mpr (.inr ⟨_,hu,_,hv,rfl⟩)⟩

theorem valid_candidates {xs : Table C S} (h : M.Valid xs) : M.Valid (M.candidates xs) := by
  intro e he
  rcases (M.mem_candidates ..).mp he with ⟨c,rfl⟩|⟨l,hl,r,hr,rfl⟩
  · rfl
  · simp only [combine,eval,h l hl,h r hr]

variable [DecidableEq S]

def pick (xs : Table C S) (s : S) := xs.find? fun e => decide (e.1 = s)

theorem pick_mem {xs : Table C S} {s : S} {e : S × Data C} (h : pick xs s = some e) :
    e ∈ xs ∧ e.1 = s :=
  ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p := fun x : S × Data C => decide (x.1 = s)) h)⟩

theorem pick_iff (xs : Table C S) (s : S) :
    Known xs s ↔ ∃ t, pick xs s = some (s,t) := by
  constructor
  · rintro ⟨t,ht⟩
    have h : (pick xs s).isSome :=
      List.find?_isSome.mpr ⟨(s,t),ht,decide_eq_true rfl⟩
    obtain ⟨⟨a,u⟩,ha⟩ := Option.isSome_iff_exists.mp h
    have eq : a = s := (pick_mem ha).2
    exact ⟨u,eq ▸ ha⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,(pick_mem ht).1⟩

def round (xs : Table C S) : Table C S :=
  M.states.items.filterMap (pick (xs ++ M.candidates xs))

theorem mem_round {xs : Table C S} {e : S × Data C} (h : e ∈ M.round xs) :
    e ∈ xs ∨ e ∈ M.candidates xs := by
  obtain ⟨_,_,hp⟩ := List.mem_filterMap.mp h
  exact List.mem_append.mp (pick_mem hp).1

theorem known_round (xs : Table C S) (s : S) :
    Known (M.round xs) s ↔ Known xs s ∨ Known (M.candidates xs) s := by
  constructor
  · rintro ⟨t,h⟩
    exact (M.mem_round h).imp (fun ht => ⟨t,ht⟩) (fun ht => ⟨t,ht⟩)
  · intro h
    have k : Known (xs ++ M.candidates xs) s := by
      simpa only [Known,List.mem_append,exists_or] using h
    obtain ⟨t,ht⟩ := (pick_iff ..).mp k
    exact ⟨t,List.mem_filterMap.mpr ⟨s,M.states.complete s,ht⟩⟩

def run : Nat → Table C S
  | 0 => []
  | k+1 => M.round (run k)

private theorem picked {xs : Table C S} {e : S × Data C}
    (h : e ∈ M.round xs) : pick (xs ++ M.candidates xs) e.1 = some e := by
  obtain ⟨s,_,hp⟩ := List.mem_filterMap.mp h
  rw [(pick_mem hp).2]
  exact hp

theorem unique {k : Nat} {e f : S × Data C}
    (he : e ∈ M.run k) (hf : f ∈ M.run k) (eq : e.1 = f.1) : e = f := by
  cases k with
  | zero => contradiction
  | succ k =>
    have h := M.picked he
    rw [eq,M.picked hf] at h
    exact Option.some.inj h.symm

theorem retain (k : Nat) {e : S × Data C} (h : e ∈ M.run k) : e ∈ M.run (k+1) := by
  obtain ⟨t,ht⟩ := (pick_iff (M.run k) e.1).mp ⟨e.2,h⟩
  have he := M.unique (pick_mem ht).1 h rfl
  rw [he] at ht
  apply List.mem_filterMap.mpr
  refine ⟨e.1,M.states.complete _,?_⟩
  unfold pick at ht ⊢
  rw [List.find?_append,ht]
  rfl

omit [DecidableEq S] in
private theorem map_injective {xs ys : Table C S}
    (unique : ∀ e ∈ xs, ∀ f ∈ ys, e.1 = f.1 → e = f)
    (eq : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons e xs ih =>
    cases ys with
    | nil => contradiction
    | cons f ys =>
      obtain ⟨h,tail⟩ := List.cons.inj eq
      rw [unique e (.head _) f (.head _) h,ih _ tail]
      exact fun _ he _ hf => unique _ (.tail _ he) _ (.tail _ hf)

/-- Stop when the list of state tags stabilizes. This compares no trees,
    even when the witnesses would be large if written out in full. -/
def loop : Nat → Table C S → Table C S
  | 0, xs => xs
  | k+1, xs =>
    let ys := M.round xs
    if xs.map Prod.fst = ys.map Prod.fst then xs else loop k ys

theorem loop_run (k l : Nat) : M.loop k (M.run l) = M.run (l+k) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [loop,Nat.add_succ,← Nat.succ_add,← ih]
    split
    · rename_i eq
      have fixed : M.run l = M.run (l+1) :=
        map_injective (fun _ he _ hf => M.unique (M.retain l he) hf) eq
      have stop : M.loop k (M.run l) = M.run l := by
        cases k with
        | zero => rfl
        | succ k => rw [loop,if_pos eq]
      rw [← fixed,stop]
    · rfl

def table := M.loop M.states.items.length []

theorem table_eq : M.table = M.run M.states.items.length := by
  simpa only [Nat.zero_add] using M.loop_run M.states.items.length 0

theorem valid_run (k : Nat) : M.Valid (M.run k) := by
  induction k with
  | zero => simp [Valid,run]
  | succ k ih =>
    intro e he
    exact (M.mem_round he).elim (ih e) (M.valid_candidates ih e)

theorem valid_table : M.Valid M.table := by rw [table_eq]; exact M.valid_run _

theorem length_run (k : Nat) : (M.run k).length ≤ M.states.items.length := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ => exact List.length_filterMap_le _ _

theorem length_table : M.table.length ≤ M.states.items.length := by
  rw [table_eq]
  exact M.length_run _

end JCA.TreeTest.Machine
