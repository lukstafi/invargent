import JCA.Maximal.Witness
import JCA.Decision.Graph
import JCA.Decision.Solve

namespace JCA.Maximal
open Pattern Certificate
variable {S X Y : Type} {rank : S → Nat} {n : Nat}
  [DecidableEq S] [DecidableEq X]

/-- Read one occurrence of x in the left term. The final test replays
    the proposed binding at every occurrence, including other coordinates. -/
def readAt (x : X) : Pattern rank X → Pattern rank Y → Option (Pattern rank Y)
  | .hole y, t => if x = y then some t else none
  | .node .., .hole _ => none
  | .node g args, .node f ys =>
    if h : f = g then
      let zs : Fin (rank g) → Pattern rank Y := h ▸ ys
      (names (rank g)).findSome? (fun i => readAt x (args i) (zs i))
    else none

theorem read_ok (x : X) (p : Pattern rank X) (σ : X → Pattern rank Y) :
    (∀ v, readAt x p (p.sub σ) = some v → v = σ x) ∧
      (occurs x p → readAt x p (p.sub σ) = some (σ x)) := by
  induction p with
  | hole y =>
    by_cases h : x = y <;> simp [readAt,sub,occurs,h]
  | node g args ih =>
    rw [sub,readAt,dif_pos rfl]
    let find := fun i => readAt x (args i) ((args i).sub σ)
    have agree (v) (h : (names (rank g)).findSome? find = some v) : v = σ x := by
      obtain ⟨i,_,ok⟩ := List.exists_of_findSome?_eq_some h
      exact (ih i).1 _ ok
    refine ⟨agree,?_⟩
    rintro ⟨j,occ⟩
    change (names (rank g)).findSome? find = _
    cases h : (names (rank g)).findSome? find with
    | none =>
      have no := List.findSome?_eq_none_iff.mp h j (mem_names j)
      exact (Option.noConfusion (no.symm.trans ((ih j).2 occ)))
    | some v => rw [agree v h]

def proposed (base : Tree rank) (P : Tuple rank n X) (Q : Tuple rank n Y) (x : X) :=
  ((names n).findSome? fun i => readAt x (P i) (Q i)).getD (lift base)

theorem proposed_ok (base : Tree rank) (P : Tuple rank n X) (Q : Tuple rank n Y)
    {σ} (eq : ∀ i, (P i).sub σ = Q i) :
    ∀ i, (P i).sub (proposed base P Q) = Q i := by
  intro i
  refine (congr_sub _ ?_).trans (eq i)
  intro x occ
  let scan := fun j => readAt x (P j) (Q j)
  change ((names n).findSome? scan).getD _ = _
  cases h : (names n).findSome? scan with
  | none =>
    have no := List.findSome?_eq_none_iff.mp h i (mem_names i)
    unfold scan at no
    rw [← eq i,(read_ok x _ σ).2 occ] at no
    contradiction
  | some v =>
    obtain ⟨j,_,ok⟩ := List.exists_of_findSome?_eq_some h
    unfold scan at ok
    rw [← eq j] at ok
    exact (read_ok x _ σ).1 _ ok

variable [DecidableEq Y]
attribute [local instance] Decision.termEq

def covers (base : Tree rank) (P : Tuple rank n X) (Q : Tuple rank n Y) : Bool :=
  let σ := proposed base P Q
  (names n).all fun i => decide ((P i).sub σ = Q i)

theorem covers_iff (A : Alphabet rank) (base : Tree rank)
    (P : Tuple rank n X) (Q : Tuple rank n Y) :
    covers base P Q = true ↔ Above (inst P) (inst Q) := by
  rw [match_iff A]
  simp only [covers,List.all_eq_true,mem_names,forall_const,decide_eq_true_eq]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨_,eq⟩ => proposed_ok base P Q eq⟩

/-- Compute term witnesses on satisfiable seeds without knowing either
    private-name alphabet in advance. -/
def witnesses (base : Tree rank) (F : Constraint rank (Fin n ⊕ Y))
    (E : Constraint rank (Fin n ⊕ X)) :
    Option (Y → Pattern rank (Fin n ⊕ X)) :=
  match Decision.unify E, Decision.unify F with
  | none, _ => some (fun _ => lift base)
  | some _, none => none
  | some μ, some ν =>
    if covers base (public ν) (public μ) then
      some (realize ν (proposed base (public ν) (public μ)))
    else none

theorem witnesses_correct (A : Alphabet rank) (base : Tree rank)
    (F : Constraint rank (Fin n ⊕ Y)) (E : Constraint rank (Fin n ⊕ X)) :
    (witnesses base F E).isSome = true ↔ Above (projects F) (projects E) := by
  unfold witnesses
  cases e : Decision.unify E with
  | none =>
    refine ⟨?_,fun _ => rfl⟩
    rintro _ g ⟨x,h⟩
    have bad := (Decision.unify_iff base E).mpr ⟨_,h⟩
    rw [e] at bad
    contradiction
  | some μ =>
    cases f : Decision.unify F with
    | none =>
      refine ⟨fun h => by contradiction,?_⟩
      intro incl
      rw [projects_mgu (Decision.unify_mgu e)] at incl
      obtain ⟨_,h⟩ := incl _ ⟨fun _ => base,fun _ => rfl⟩
      have bad := (Decision.unify_iff base F).mpr ⟨_,h⟩
      rw [f] at bad
      contradiction
    | some ν =>
      rw [projects_mgu (Decision.unify_mgu e),projects_mgu (Decision.unify_mgu f),
        ← covers_iff A base]
      cases h : covers base (public ν) (public μ) <;> simp [h]

theorem witnesses_sound (A : Alphabet rank) (base : Tree rank)
    {F : Constraint rank (Fin n ⊕ Y)} {E : Constraint rank (Fin n ⊕ X)} {w}
    (yes : witnesses base F E = some w) : Witnesses F E w := by
  unfold witnesses at yes
  split at yes
  · rename_i h
    intro g x ok
    have bad := (Decision.unify_iff base E).mpr ⟨_,ok⟩
    rw [h] at bad
    contradiction
  · contradiction
  · rename_i μ ν e f
    split at yes
    · rename_i h
      cases yes
      obtain ⟨σ,eq⟩ := (match_iff A _ _).mp ((covers_iff A base _ _).mp h)
      exact realized (Decision.unify_mgu e) (Decision.unify_mgu f) (proposed_ok base _ _ eq)
    · contradiction

end JCA.Maximal
