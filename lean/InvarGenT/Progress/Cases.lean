import InvarGenT.Progress.Heads
import InvarGenT.Indexed.Infer

namespace InvarGenT.Progress.Screen
open Indexed View

/-- Rows are read directly from the annotated integer-indexed source. -/
structure Cases where
  {n : Nat}
  arms : Fin n → Arm
  m : Fin n → Nat
  guards : (i : Fin n) → Fin (m i) → Guard

namespace Cases
variable (c : Cases)

def matrix : Matrix :=
  ⟨fun i => (c.arms i).erase,c.m,fun i j => (c.guards i j).left.erase,
    fun i j => (c.guards i j).right.erase⟩

def rows (head : Head) (i : Fin c.n) : Option Row := do
  let Γ ← head.locals (c.arms i)
  comparisons Γ (c.matrix.l i) (c.matrix.r i)

theorem accepts {head : Head} {ps ρ a}
    (ok : verify ps (c.rows head)) (view : head.describes ρ a) (pre : allHold ρ ps) :
    c.matrix.accepts a := by
  obtain ⟨i,row,eq,yes⟩ := verified ok ρ pre
  rw [rows] at eq
  obtain ⟨Γ,found,generated⟩ := Option.bind_eq_some.mp eq
  obtain ⟨Δ,pat,lift⟩ := locate view found
  refine ⟨i,Δ,pat,fun j => ?_⟩
  obtain ⟨x,y,left,right,le⟩ := comparisons_sound generated yes j
  exact ⟨x,y,lift _ _ left,lift _ _ right,le⟩

theorem fallback {declared possible t} (ok : verify [] (c.rows .any)) :
    c.matrix.covers declared possible 0 t := by
  intro a _
  exact c.accepts (ρ := fun _ => 0) ok trivial (by simp [allHold])

def needs (i : Fin c.n) : Bool :=
  match c.arms i with
  | .bind x => (List.ofFn fun j => reads x (c.matrix.l i j) || reads x (c.matrix.r i j)).any id
  | _ => false

theorem needs_sound {i} (hit : c.needs i) : c.matrix.requiresInt := by
  rw [needs] at hit
  split at hit
  · rename_i x eq
    obtain ⟨_,m,test⟩ := List.any_eq_true.mp hit
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
    exact ⟨i,x,j,by simp [matrix,eq,Arm.erase],(Bool.or_eq_true ..).mp test⟩
  · contradiction

theorem integer {declared possible} (ok : verify [] (c.rows .integer)) (n : Int) :
    c.matrix.covers declared possible 0 (.int n) := by
  intro a h
  cases h
  exact c.accepts (ρ := fun _ => n) ok rfl (by simp [allHold])

def premise (labels : List Nat) (d : Decl) :=
  d.guard ++ (List.ofFn d.field).flatMap (bounds labels)

def family (signature : List Decl) (labels : List Nat) (tag : Nat) : Bool :=
  signature.all fun d => d.tag != tag || verify (premise labels d) (c.rows (.block d))

theorem family_sound {signature labels tag} (ok : c.family signature labels tag) (n : Int) :
    c.matrix.covers (declared signature) (invariant labels) 1 (.data tag [] [n]) := by
  intro a h
  generalize ty : Ty.data tag [] [n] = t at h
  cases h with
  | scalar _ plain => rw [← ty] at plain; exact False.elim plain
  | @block _ k i τ fields member condition children =>
    obtain ⟨d,mem,rfl⟩ := member
    change Ty.data tag [] [n] = Ty.data d.tag [] [i] at ty
    have same := (Ty.data.inj ty).1
    have yes := List.all_eq_true.mp ok d mem
    have covered := ((Bool.or_eq_true ..).mp yes).resolve_left (by simp [same])
    apply c.accepts (ρ := τ) covered
    · change View.block (d.ctor.result i) d.ctor fields = sketch d τ
      have field (j) : fields j = .leaf ((d.field j).eval τ) := by
        have child := children j
        generalize fields j = a at child ⊢
        cases child; rfl
      rw [funext field,← condition.1]
      rfl
    · apply (all_append ..).mpr
      refine ⟨condition.2,?_⟩
      rw [all_heads]
      intro t member
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
      apply (bounds_iff ..).mpr
      have child := children j
      generalize fields j = a at child
      cases child
      assumption

end Cases
end InvarGenT.Progress.Screen
