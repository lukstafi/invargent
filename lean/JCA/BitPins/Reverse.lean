import JCA.BitPins.Force
import JCA.Partition.Triples

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance)

variable {S H : Type} {rank : S → Nat}

/-- The complete example has already excluded every visible
    constructor except the base constant. Keep all the parameters. -/
def project : Pattern rank H → Pattern binary H
  | .hole p => .hole p
  | .node .. => lift (flag false)

theorem project_fresh {R : Instance} {P : R.Var → Pattern rank H} (h : Fresh R.U P) :
    Fresh R.U (project ∘ P) := by
  intro i hi
  obtain ⟨p,eq,avoid⟩ := h i hi
  refine ⟨p,by rw [Function.comp_apply,eq]; rfl,?_⟩
  intro j lt
  have miss := avoid j lt
  rw [Function.comp_apply]
  cases e : P j with
  | hole q => rw [e] at miss; exact miss
  | node => exact no_lift _ _

variable {M : Markers rank} {R : Instance} {P : R.Var → Pattern rank H}
    {k : Nat} {V : Paint rank R k} (ok : LinearExamples.Covers (probes M R V) (inst P))
include ok

omit ok in
theorem zero_image : inst (project ∘ P) (fun _ => flag false) := by
  refine ⟨fun _ => flag false,fun x => ?_⟩
  rw [Function.comp_apply]
  cases P x with
  | hole => rfl
  | node => exact (eval_lift _ _).symm

/-- Every Boolean completion embeds as a completion in the original
    algebra. Outputs need not be independent or ground. -/
theorem simulation {g : R.Var → Tree binary} (m : inst (project ∘ P) g) :
    inst P (M.embed ∘ g) := by
  obtain ⟨θ,e⟩ := m
  refine ⟨M.embed ∘ θ,fun x => ?_⟩
  rw [Function.comp_apply,e,Function.comp_apply]
  rcases shape ok x with eq | ⟨p,eq⟩
  · rw [eq,eval_lift]
    change M.embed ((lift (flag false) : Pattern binary H).eval θ) = M.base
    rw [eval_lift]; rfl
  · rw [eq]; rfl

theorem transfer (sep : Separates M R V) (row : Ordinary (R.D rank) (R.C rank) (inst P)) : R.Target binary := by
  apply (prefix_patterns R.U two _ _).mpr
  refine ⟨H,project ∘ P,project_fresh (fresh ok sep),fun _ =>
    ⟨⟨_,zero_image,(premise_iff R _).mpr (fun _ => rfl)⟩,?_⟩⟩
  intro g mem active
  have h := (premise_iff R _).mp active
  have source : Holds (R.D rank) (M.embed ∘ g) :=
    (premise_iff R _).mpr (fun t => congrArg M.embed (h t))
  have result := (row ()).2 _ (simulation ok mem) source
  exact (conclusion_iff R _).mpr (fun t => M.embed_injective ((conclusion_iff R _).mp result t))

omit ok

/-- The original binding count now applies in an algebra of two
    constants, regardless of the arities in the starting signature. -/
theorem probes_iff (sep : Separates M R V) :
    Plain (R.D rank) (R.C rank) (probes M R V) ↔ R.Feasible := by
  rw [plain_patterns]
  constructor
  · rintro ⟨H,P,row,cover⟩
    exact Instance.reverse two (fun _ => Nat.zero_le _) (transfer cover sep row)
  · rintro ⟨f,h⟩
    exact ⟨_,_,ordinary M h,probes_covered M h V⟩

theorem reverse (yes : target M R) : R.Feasible :=
  (probes_iff (bits_separate M R)).mp yes

theorem reduction (M : Markers rank) (R : Instance) : target M R ↔ R.Feasible :=
  ⟨reverse,forward M⟩

theorem triples (M : Markers rank) (promise : R.Three) : target M R ↔ R.Triples :=
  (reduction M R).trans promise.iff_feasible.symm

end JCA.BitPins
