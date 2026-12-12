import JCA.PurePin.Search

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable {X : Type} [DecidableEq X]
    (xs : List X) (D C : Edges X) (h : X → Nat)

def keys := Decision.distinct (xs.map (Monadic.classes (D ++ C)))

/-- Enumerate one translation per component of the combined graph.
    No input term or generated strategy needs to be unfolded. -/
def solve : Option (X → Nat) :=
  let rep := Monadic.classes (D ++ C)
  let hit := fun v => check D C h (v ∘ rep)
  (search hit (xs.map h).sum (keys xs D C) (fun _ => 0)).map (· ∘ rep)

theorem solve_sound {s} (hit : solve xs D C h = some s) :
    check D C h s = true := by
  obtain ⟨_,ok,rfl⟩ := Option.map_eq_some'.mp hit
  have yes := found ok
  exact yes

variable (all : ∀ x, x ∈ xs)
include all

theorem solve_iff (A : Kit rank) :
    (solve xs D C h).isSome = true ↔ Problem A D C h := by
  constructor
  · intro yes
    obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp yes
    exact write A _ _ _ all (check_sound D C h s (solve_sound xs D C h e) A all)
  · intro yes
    obtain ⟨s,d,c,f,cap⟩ := (finite all A).mp yes
    let rep := Monadic.classes (D ++ C)
    let v (x : X) := if x ∈ keys xs D C then s x else 0
    have eq : v ∘ rep = s := by
      funext x
      have mem : rep x ∈ keys xs D C :=
        (Decision.mem_distinct _ _).mpr (List.mem_map.mpr ⟨x,all _,rfl⟩)
      simp only [Function.comp_apply,v,if_pos mem]
      exact fix (D ++ C) s (fun e m => (List.mem_append.mp m).elim (d e) (c e)) x
    simp only [solve,Option.isSome_map']
    apply find (v := v)
    · change check D C h (v ∘ rep) = true
      rw [eq]
      exact (check_iff D C h s).mpr ⟨d,c,f⟩
    · intro x
      unfold v
      split <;> first | exact cap x | exact Nat.zero_le _
    · intro x no
      exact (if_neg no).symm

def emit (A : Kit rank) :=
  (solve xs D C h).map fun s => graph xs (plan A h s)

theorem emit_sound (A : Kit rank) {E} (hit : emit xs D C h A = some E) :
    Ordinary (terms rank D) (terms rank C) (projects E) ∧
    LinearExamples.Covers [sample A h] (projects E) := by
  obtain ⟨s,found,rfl⟩ := Option.map_eq_some'.mp hit
  rw [(graph_presents all (plan A h s)).eq,covers]
  exact check_sound D C h s (solve_sound xs D C h found) A all

end JCA.PurePin
