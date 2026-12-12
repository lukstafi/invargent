import JCA.Tiling.Examples

/- Run separately with lake env lean JCA/Tiling/Smoke.lean. This uses
   the executable compiler, including the two finite equation lists. -/
namespace JCA.Tiling.Torus.Examples

local instance : DecidableRel blocked.horizontal := by unfold blocked; infer_instance
local instance : DecidableRel blocked.vertical := by unfold blocked; infer_instance

def stats (n : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let J := run n blocked tiles
  (J.size, (J.D false).length, (J.C false).length, (J.D true).length, (J.C true).length)

#guard stats 0 == (188, 148, 40, 148, 46)
#guard stats 1 == (762, 626, 136, 626, 157)
#guard stats 2 == (1692, 1444, 248, 1444, 288)

end JCA.Tiling.Torus.Examples
