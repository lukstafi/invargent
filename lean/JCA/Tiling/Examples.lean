import JCA.Tiling.Promise

namespace JCA.Tiling.Torus.Examples

/-- A horizontal step is allowed only from false to true. No two
    consecutive steps can both be legal. -/
def blocked : Domino Bool 1 where
  horizontal x y := x = false ∧ y = true
  vertical _ _ := True
  word _ := false

def tiles := Bounded.bits.toCover
noncomputable def instanceAt (n : Nat) := compile n blocked tiles

theorem rich (n : Nat) : Rich n blocked where
  fits := Nat.two_pow_pos _
  legal v := by
    cases v
    · exact ⟨false,true,rfl,rfl⟩
    · exact ⟨false,true,trivial⟩

theorem impossible (n : Nat) : ¬ ∃ G, blocked.Tiled n G := by
  rintro ⟨G,ok⟩
  let z := address n 0
  have h := address_length n 0
  have first := (ok.horizontal z z h h).2
  have next := (ok.horizontal (inc z) z (by simp [z]) h).1
  exact Bool.noConfusion (first.symm.trans next)

/-- A guaranteed separation between pointwise feasibility and a uniform
    equational answer, for every bit width including the one-cell torus. -/
theorem negative (n : Nat) :
    let J := instanceAt n
    Sentence J.U J.D J.C ∧ ¬ HasPrefixAnswer J.U J.D J.C :=
  ⟨promise tiles (rich n),fun h => impossible n ((compile_iff n blocked tiles).mp h)⟩

def freeTiles : Domino Bool 1 where
  horizontal _ _ := True
  vertical _ _ := True
  word _ := false

theorem positive (n : Nat) :
    let J := compile n freeTiles tiles
    HasPrefixAnswer J.U J.D J.C :=
  (compile_iff n freeTiles tiles).mpr
    ⟨fun _ _ => false,fun _ _ _ _ => trivial,fun _ _ _ _ => trivial,fun _ => rfl⟩

end JCA.Tiling.Torus.Examples
