import JCA.Thesis.Game
import JCA.Thesis.Solve

namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {E Y V : S → Type}

/-- One ordinary branch of strict joint constraint abduction. -/
def Live {A : Type} (D C : A → Prop) := (∃ a, D a) ∧ ∀ a, D a → C a

theorem live_product {G J : Tests Y V} :
    Live (fun r : Family Y V => ∀ s, G s (r s)) (fun r => ∀ s, J s (r s)) ↔
      ∀ s, Live (G s) (J s) := by
  classical
  constructor
  · rintro ⟨⟨r,ok⟩,rel⟩ s
    refine ⟨⟨r s,ok s⟩,?_⟩
    intro t ht
    let u : Family Y V := fun z => if h : s = z then h ▸ t else r z
    have hu : ∀ z, G z (u z) := by
      intro z
      by_cases eq : s = z
      · subst z; simpa [u]
      · simpa [u,eq] using ok z
    simpa [u] using rel u hu s
  · intro h
    exact ⟨⟨fun s => (h s).1.choose,fun s => (h s).1.choose_spec⟩,
      fun r ok s => (h s).2 _ (ok s)⟩

def Tests.withGuards (G : Tests Y V) (M : Sem Y E V) (g : Guards E) : Tests Y V :=
  fun s t => G s t ∧ g.At s (M s t)

theorem Tests.guards_iff {G : Tests Y V} {M : Sem Y E V} {g : Guards E} {r : Family Y V} :
    (∀ s, G.withGuards M g s (r s)) ↔ (∀ s, G s (r s)) ∧ g.Holds (readSide M r) := by
  rw [Guards.holds_iff]
  exact ⟨fun h => ⟨fun s => (h s).1,fun s => (h s).2⟩,fun h s => ⟨h.1 s,h.2 s⟩⟩

/-- A conjunctive matrix with one pure part per side sort. -/
structure Matrix (F : Signature S K) (E Y V : S → Type) (X : Type) where
  types : Equations F E X
  side : Tests Y V

namespace Matrix

variable (M : Sem Y E V) (D C : Matrix F E Y V X)

def Holds (r : Row F V X Y) :=
  D.types.Holds (readSide M r.side) r.types ∧ ∀ s, D.side s (r.side s)

variable [DecidableEq X] [DecidableEq K]

theorem solved {d : Solution F E X} (eq : D.types.solve = some d) (r : Row F V X Y) :
    D.Holds M r ↔ Realizes d.pat M (D.side.withGuards M d.guard) r := by
  rw [Holds,D.types.solve_exact V,eq,Realizes,Tests.guards_iff]
  constructor
  · rintro ⟨⟨_,h,guard,inst⟩,side⟩
    cases h
    exact ⟨⟨side,guard⟩,inst⟩
  · rintro ⟨⟨side,guard⟩,inst⟩
    exact ⟨⟨d,rfl,guard,inst⟩,side⟩

/-- Bidirectional compiler for validity and individual escape atoms.
    A positive game always supplies a row because the sorts are inhabited. -/
theorem positive (Q : Prefix X Y) (many : Ty.Diverse F V) (init : Family Y V) :
    Q.Wins (D.Holds M) ↔ ∃ d, D.types.solve = some d ∧ Q.Fresh d.pat ∧
      ∀ s, Nonempty (Component Q d.pat M (D.side.withGuards M d.guard) s) := by
  cases eq : D.types.solve with
  | none =>
    constructor
    · rintro ⟨play,_,ok⟩
      have sat := (ok ⟨fun _ => many.choose,init⟩).1
      obtain ⟨d,h,_⟩ := (D.types.solve_exact V _ _).mp sat
      rw [eq] at h; contradiction
    · rintro ⟨_,h,_⟩; contradiction
  | some d =>
    have h := funext (fun r => propext (D.solved M eq r))
    rw [h,compatibility many init]
    simp

def residual (d : Solution F E X) :=
  (C.types.subst (fun _ => id) d.pat).scan.rigid

def extend (d : Solution F E X) (r : Family Y V) (θ : X → Ty F V) : Row F V X Y :=
  ⟨fun x => (d.pat x).eval (readSide M r) θ,r⟩

theorem all_extensions (d : Solution F E X) (many : Ty.Diverse F V) (r : Family Y V) :
    (∀ θ, C.Holds M (extend M d r θ)) ↔
      ∃ j, C.residual d = some j ∧ ∀ s, C.side.withGuards M j s (r s) := by
  let es := C.types.subst (fun _ => id) d.pat
  have rigid := (es.scan_correct (V := V) (Equations.covered es)).rigid many (readSide M r)
  have eq (θ : X → Ty F V) : es.Holds (readSide M r) θ ↔
      C.types.Holds (readSide M r) (extend M d r θ).types := Equations.holds_subst
  constructor
  · intro all
    obtain ⟨j,e,h⟩ := rigid.mp (fun θ => (eq θ).mpr (all θ).1)
    exact ⟨j,e,Tests.guards_iff.mpr ⟨(all (fun _ => many.choose)).2,h⟩⟩
  · rintro ⟨j,e,ok⟩ θ
    obtain ⟨side,guards⟩ := Tests.guards_iff.mp ok
    exact ⟨(eq θ).mp (rigid.mpr ⟨j,e,guards⟩ θ),side⟩

/-- Type conclusions are tested with *all* choices of residual holes.
    Liveness of this same branch lets the reverse implication recover
    every single-sort entailment. -/
theorem strict (many : Ty.Diverse F V) :
    Live (D.Holds M) (C.Holds M) ↔
      ∃ d j, D.types.solve = some d ∧ C.residual d = some j ∧
        ∀ s, Live (D.side.withGuards M d.guard s) (C.side.withGuards M j s) := by
  constructor
  · rintro ⟨⟨r,sat⟩,rel⟩
    obtain ⟨d,eq,_⟩ := (D.types.solve_exact V _ _).mp sat.1
    have first := ((D.solved M eq r).mp sat).1
    have all (u : Family Y V) (hu : ∀ s, D.side.withGuards M d.guard s (u s)) :
        ∀ θ, C.Holds M (extend M d u θ) := by
      intro θ
      exact rel _ ((D.solved M eq _).mpr ⟨hu,θ,fun _ => rfl⟩)
    obtain ⟨j,e,_⟩ := (C.all_extensions M d many _).mp (all r.side first)
    refine ⟨d,j,eq,e,live_product.mp ⟨⟨r.side,first⟩,?_⟩⟩
    intro u hu
    obtain ⟨k,hk,ok⟩ := (C.all_extensions M d many _).mp (all u hu)
    cases Option.some.inj (hk.symm.trans e)
    exact ok
  · rintro ⟨d,j,eq,e,localOK⟩
    obtain ⟨⟨u,hu⟩,rel⟩ := live_product.mpr localOK
    let base := fun _ : X => many.choose
    refine ⟨⟨extend M d u base,(D.solved M eq _).mpr ⟨hu,base,fun _ => rfl⟩⟩,?_⟩
    rintro ⟨types,side⟩ sat
    obtain ⟨guard,θ,inst⟩ := (D.solved M eq _).mp sat
    change ∀ x, types x = (d.pat x).eval (readSide M side) θ at inst
    rw [funext inst]
    exact (C.all_extensions M d many side).mpr ⟨j,e,rel _ guard⟩ θ

end Matrix
end JCA.Thesis
