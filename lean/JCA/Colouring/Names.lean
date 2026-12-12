import JCA.Colouring.Size

namespace JCA.Colouring
open Pattern
variable {S X Y : Type} {rank : S → Nat}

theorem renamed_pair (K : Kit rank) (σ : X → Pattern rank Y) (l r : Pattern rank X) :
    (K.pair l r).sub σ = K.pair (l.sub σ) (r.sub σ) := by
  rw [Kit.pair,Kit.pair,sub]
  congr 1
  funext i
  split
  · rfl
  · split
    · rfl
    · exact sub_lift _ _

namespace Pins

def template (rank : S → Nat) : Constraint rank Bool := [⟨hole false,hole true⟩]
def name (n m : Nat) : Bool → Idx n m
  | false => y n m
  | true => z n m

theorem distinct (n m : Nat) {i j : Bool} (eq : name n m i = name n m j) : i = j := by
  cases i <;> cases j <;> simp [name,y,z] at *

theorem fixed (n m : Nat) : D rank n m =
    (template rank).map (Eqn.map (fun i => hole (name n m i))) := rfl

theorem outputs (n m : Nat) (i : Bool) : ¬ U n m (name n m i) := by
  cases i <;> simp [U,name,y,z]

end Pins

namespace Six
variable (K : Kit rank) (b : Bool)

def template : Constraint rank (Option (Fin 6)) :=
  (indices 6).map fun j => ⟨hole (some j), K.pair (lift (K.raw j)) (hole none)⟩

def name (n : Nat) : Option (Fin 6) → Idx n
  | some j => h n b j
  | none => r n

theorem distinct (n : Nat) {i j : Option (Fin 6)} (eq : name b n i = name b n j) : i = j := by
  cases i <;> cases j <;> cases b <;>
    simp [name,h,r,offset,Fin.ext_iff] at * <;> omega

theorem inputs (n : Nat) (i : Option (Fin 6)) : U n b (name b n i) := by
  cases i with
  | none => exact late _
  | some j => exact (early b j).1

/-- The premise is one fixed system over seven names. Only the injection
    of those names into the quantified coordinates depends on n. -/
theorem fixed (n : Nat) : D b K n =
    (template K).map (Eqn.map (fun i => hole (name b n i))) := by
  simp [D,template,Function.comp_def,List.map_map,Eqn.map,renamed_pair,sub,name]

end Six
end JCA.Colouring
