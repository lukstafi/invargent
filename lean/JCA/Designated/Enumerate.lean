import JCA.Designated.Shallow
import JCA.Decision.Graph

namespace JCA.Designated
open Pattern Certificate Decision

variable {S X : Type} {rank : S → Nat} {n : Nat}

def lists (xs : List X) : Nat → List (List X)
  | 0 => [[]]
  | k+1 => [] :: (xs.flatMap fun x => (lists xs k).map (x :: ·))

theorem lists_iff (xs ys : List X) (k : Nat) :
    ys ∈ lists xs k ↔ ys.length ≤ k ∧ ys ⊆ xs := by
  induction k generalizing ys with
  | zero => cases ys <;> simp [lists]
  | succ k ih =>
    cases ys with
    | nil => simp [lists]
    | cons y ys =>
      simp only [lists,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,
        List.cons.injEq,List.length_cons,Nat.succ_le_succ_iff,List.cons_subset]
      exact ⟨fun ⟨_,m,_,h,rfl,rfl⟩ => ⟨((ih _).mp h).1,m,((ih _).mp h).2⟩,
        fun ⟨le,m,sub⟩ => ⟨_,m,_,(ih _).mpr ⟨le,sub⟩,rfl,rfl⟩⟩

def atoms (ts : List (Term rank n)) : System rank n :=
  ts.flatMap fun p => ts.map fun q => ⟨p,q⟩

theorem atoms_iff (ts : List (Term rank n)) (e : Eqn rank (Fin n)) :
    e ∈ atoms ts ↔ e.lhs ∈ ts ∧ e.rhs ∈ ts := by
  cases e
  simp [atoms]

def systems (rank : S → Nat) (n : Nat) (letters : List S) (k : Nat) :=
  lists (atoms (terms rank letters (names n) k)) n

theorem systems_iff {letters : List S} (all : ∀ s, s ∈ letters) (E : System rank n) (k : Nat) :
    E ∈ systems rank n letters k ↔ Bounded k E := by
  rw [systems,lists_iff,Bounded]
  apply and_congr_right
  intro _
  simp only [List.subset_def,atoms_iff,mem_terms all,mem_names,implies_true,and_true,sides,
    List.forall_mem_append,List.forall_mem_map]
  exact ⟨fun h => ⟨fun e m => (h m).1,fun e m => (h m).2⟩,
    fun ⟨l,r⟩ e m => ⟨l e m,r e m⟩⟩

variable (check : System rank n → Bool) (letters : List S)

/-- Try smaller heights first, to avoid constructing a large final
    universe when a small presentation already passes. -/
def search : Nat → Option (System rank n)
  | 0 => (systems rank n letters 0).find? check
  | k+1 => match search k with
    | some E => some E
    | none => (systems rank n letters (k+1)).find? check

theorem search_sound {k : Nat} {E} (h : search check letters k = some E) : check E := by
  induction k with
  | zero => exact List.find?_some h
  | succ k ih =>
    rw [search] at h
    split at h
    · rename_i F hit
      cases h
      exact ih hit
    · exact List.find?_some h

theorem search_complete (all : ∀ s, s ∈ letters) {k : Nat} {E} (size : Bounded k E)
    (ok : check E) : (search check letters k).isSome := by
  have hit : ((systems rank n letters k).find? check).isSome :=
    Option.isSome_iff_ne_none.mpr fun no =>
      List.find?_eq_none.mp no E ((systems_iff all E k).mpr size) ok
  cases k with
  | zero => exact hit
  | succ k =>
    rw [search]
    split
    · rfl
    · exact hit

end JCA.Designated
