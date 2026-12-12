import JCA.Restricted.Semantics

namespace JCA.Restricted
open Programs Pattern

variable {S X H B : Type} {r : S → Nat}

/-- A variable is a wildcard. Repeated appearances do not test equality
    in this predicate. -/
def Sees : Pattern r H → Tree r → Prop
  | .hole _, _ => True
  | .node s args,t => ∃ f, t = .node s f ∧ ∀ i, Sees (args i) (f i)

theorem sees_node (s : S) (args : Fin (r s) → Pattern r H) (f : Fin (r s) → Tree r) :
    Sees (.node s args) (.node s f) ↔ ∀ i, Sees (args i) (f i) := by
  rw [Sees]
  constructor
  · rintro ⟨g,h,a⟩
    have eq := eq_of_heq (Tree.node.inj h).2
    exact eq.symm ▸ a
  · exact fun h => ⟨f,rfl,h⟩

theorem seen (p : Pattern r H) (ρ : H → Tree r) : Sees p (p.eval ρ) := by
  induction p with
  | hole => trivial
  | node s args ih => exact ⟨_,rfl,ih⟩

theorem sees_sub (p : Pattern r H) (f : H → Pattern r B) (b : H → Tree r) :
    Sees (p.sub f) (p.eval b) ↔ ∀ y, occurs y p → Sees (f y) (b y) := by
  induction p with
  | hole x =>
    constructor
    · intro h y eq; cases (show y = x from eq); exact h
    · exact fun h => h x rfl
  | node s args ih =>
    rw [sub,eval,sees_node]
    simp only [ih]
    constructor
    · rintro h y ⟨j,o⟩; exact h j y o
    · exact fun h j y o => h y ⟨j,o⟩

def Linear (xs : List X) (p : X → Pattern r H) :=
  (xs.flatMap fun x => (p x).vars).Nodup

theorem glue (base : Tree r) (xs : List X) (p : X → Pattern r H)
    (g : X → Tree r) (nd : Linear xs p)
    (each : ∀ x ∈ xs, ∃ ρ, g x = (p x).eval ρ) :
    ∃ ρ, ∀ x ∈ xs, g x = (p x).eval ρ := by
  classical
  induction xs with
  | nil => exact ⟨fun _ => base,fun _ h => by cases h⟩
  | cons x xs ih =>
    rw [Linear,List.flatMap_cons,List.Nodup,List.pairwise_append] at nd
    obtain ⟨_,tail,disjoint⟩ := nd
    obtain ⟨ρ,h⟩ := each x (.head _)
    obtain ⟨θ,e⟩ := ih tail (fun y m => each y (.tail _ m))
    refine ⟨fun v => if v ∈ (p x).vars then ρ v else θ v,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl | inTail
    · exact h.trans (congr_eval _ fun v o => (if_pos ((mem_vars ..).mpr o)).symm)
    · refine (e y inTail).trans (congr_eval _ ?_)
      intro v occ
      have no : v ∉ (p x).vars := fun hx =>
        disjoint v hx v (List.mem_flatMap.mpr ⟨y,inTail,(mem_vars ..).mpr occ⟩) rfl
      exact (if_neg no).symm

theorem each_nd {xs : List X} {p : X → Pattern r H} (nd : Linear xs p) (x : X) (m : x ∈ xs) :
    (p x).vars.Nodup := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    rw [Linear,List.flatMap_cons,List.Nodup,List.pairwise_append] at nd
    rcases List.mem_cons.mp m with rfl | h
    · exact nd.1
    · exact ih nd.2.1 h

theorem from_seen (base : Tree r) (p : Pattern r H) (nd : p.vars.Nodup)
    (t : Tree r) (ok : Sees p t) : ∃ ρ, t = p.eval ρ := by
  induction p generalizing t with
  | hole x => exact ⟨fun _ => t,rfl⟩
  | node s args ih =>
    obtain ⟨f,rfl,h⟩ := ok
    let js := List.ofFn fun i : Fin (r s) => i
    have all (i) : i ∈ js := List.mem_ofFn.mpr ⟨i,rfl⟩
    have lin : Linear js args := by
      simp only [Linear,List.flatMap_def,js,Binary.map_ofFn]
      exact nd
    obtain ⟨ρ,e⟩ := glue base js args f lin (fun i m => ih i (each_nd lin i m) _ (h i))
    exact ⟨ρ,congrArg (Tree.node s) (funext fun i => e i (all i))⟩

theorem inst_iff (base : Tree r) (xs : Roster X) (p : X → Pattern r H)
    (nd : Linear xs.items p) (g : X → Tree r) :
    inst p g ↔ ∀ x, Sees (p x) (g x) := by
  constructor
  · rintro ⟨ρ,h⟩ x
    rw [h]; exact seen _ _
  · intro h
    obtain ⟨ρ,e⟩ := glue base xs.items p g nd
      (fun x m => from_seen base _ (each_nd nd x m) _ (h x))
    exact ⟨ρ,fun x => e _ (xs.complete x)⟩

end JCA.Restricted
