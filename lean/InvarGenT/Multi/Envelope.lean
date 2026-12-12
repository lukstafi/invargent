import InvarGenT.Multi.Distinguish
import InvarGenT.Multi.SparseCost

/- Decide whether a least or greatest solution exists, even when the
   syntactic Horn tests fail. Try excluding each candidate forced bit. -/
namespace InvarGenT.Lattice.Multi

namespace System
variable {α : Type} (S : System α)

def forbid (x : α) : System α := ⟨⟨.bit x,.lit false⟩ :: S.rules⟩

theorem forbidden (x : α) (b : Bits α) :
    (S.forbid x).Models b ↔ ¬b x ∧ S.Models b := by
  simp only [Models,forbid,List.forall_mem_cons]
  apply and_congr_left'
  change (b x → false = true) ↔ _
  simp

variable [DecidableEq α]

/-- Store the intersection of all models on the listed cells. -/
def backbone (xs : List α) : Bits α :=
  let keys := xs.filter fun x => ((S.forbid x).solve xs).isNone
  fun x => decide (x ∈ keys)

theorem forced {xs : List α} (cover : S.Covered xs) {x : α} (m : x ∈ xs) :
    S.backbone xs x ↔ ∀ b, S.Models b → b x := by
  have extended : (S.forbid x).Covered xs := by
    intro q mq
    rcases List.mem_cons.mp mq with rfl | rest
    · simp [Circuit.support]
    · exact cover _ rest
  rw [backbone,decide_eq_true_eq,List.mem_filter,and_iff_right m]
  have eq (o : Option (Bits α)) : o.isNone ↔ ¬o.isSome := by cases o <;> simp
  rw [eq,System.complete extended]
  simp only [forbidden]
  constructor
  · intro no b h
    exact Classical.byContradiction fun skip => no ⟨b,skip,h⟩
  · rintro all ⟨b,no,ok⟩
    exact no (all _ ok)

end System

namespace Task
variable {p : Order} (D : Task p)

def envelope : Direction → Table p
  | .low => D.sparse.backbone D.projectedCells
  | .high => Bits.flip (D.sparse.dual.backbone D.projectedCells)

theorem low_bit {c : Cell p} (m : c ∈ D.cells) :
    D.envelope .low c ↔ ∀ f, D.Good f → f c := by
  rw [envelope,D.sparse.forced D.projected_cover ((D.same_cells _).mpr m)]
  simp only [sparse_iff]

theorem high_bit {c : Cell p} (m : c ∈ D.cells) :
    D.envelope .high c ↔ ∃ f, D.Good f ∧ f c := by
  rw [envelope,Bits.flip,Bool.not_eq_true',Bool.eq_false_iff]
  change (¬D.sparse.dual.backbone D.projectedCells c) ↔ _
  rw [D.sparse.dual.forced D.projected_dual_cover ((D.same_cells _).mpr m),
    Classical.not_forall]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨ok,no⟩ := Classical.not_imp.mp h
    exact ⟨b.flip,(D.sparse_iff _).mp ((D.sparse.dual_iff _).mp ok),
      by simp [Bits.flip,Bool.eq_false_iff.mpr no]⟩
  · rintro ⟨f,ok,yes⟩
    refine ⟨Bits.flip f,fun h => ?_⟩
    have no := h ((D.sparse.dual_iff _).mpr (by simpa only [Bits.flip_flip,sparse_iff] using ok))
    simp [Bits.flip,yes] at no

theorem good_ext {f g : Table p} (h : D.Good f)
    (same : ∀ c ∈ D.cells, f c = g c) : D.Good g := by
  obtain ⟨t,sc,hit⟩ := (D.coherent_iff _).mp h.1
  have also : D.Realizes t g := fun x hx v mv =>
    (hit x hx v mv).trans (same _ (D.reachable hx mv))
  exact ⟨(D.coherent_iff _).mpr ⟨_,sc,also⟩,
    (D.realizes_iff sc also).mpr ((D.realizes_iff sc hit).mp h.2)⟩

/-- Compare across all models and all inputs, including inputs outside
    the premise. Each name is compared in its own scope. -/
def Best (r : Reading) (d : Direction) (t : Terms p) :=
  D.Solution r t ∧ ∀ u, D.Solution r u → match d with
    | .low => D.Below t u
    | .high => D.Below u t

theorem ordered {t u : Terms p} (le : D.Below t u) (b : Bool) (c : Cell p)
    (m : c ∈ D.cells) : D.tabulate b t c → D.tabulate b u c :=
  le _ ((D.mem_active _).mp (D.active_cell m)).1 (D.lookup c b).atBit (D.lookup c b).env

theorem best_envelope {r : Reading} {d : Direction} {t : Terms p}
    (live : r.Live D.pre) (best : D.Best r d t) : D.Good (D.envelope d) := by
  obtain ⟨⟨sc,ok⟩,bound⟩ := best
  have model := D.tabulate_good false sc ((D.local_iff live _).mpr ok)
  apply D.good_ext model
  intro c m
  rw [Bool.eq_iff_iff]
  cases d with
  | low =>
    rw [low_bit _ m]
    refine ⟨fun bit f h => ?_,fun all => all _ model⟩
    obtain ⟨u,red,hit,valid⟩ := (D.good_iff live _).mp h
    rw [← D.roundtrip red hit m false]
    exact D.ordered (bound u ⟨D.reduced_scoped red,valid⟩) _ _ m bit
  | high =>
    rw [high_bit _ m]
    refine ⟨fun bit => ⟨_,model,bit⟩,?_⟩
    rintro ⟨f,h,bit⟩
    obtain ⟨u,red,hit,valid⟩ := (D.good_iff live _).mp h
    rw [← D.roundtrip red hit m false] at bit
    exact D.ordered (bound u ⟨D.reduced_scoped red,valid⟩) _ _ m bit

end Task
end InvarGenT.Lattice.Multi
