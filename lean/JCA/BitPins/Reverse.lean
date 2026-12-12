import JCA.BitPins.Force
import JCA.Partition.Triples

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance)

variable {S H : Type} {rank : S → Nat}

/-- The complete example has ruled out every visible constructor
    except the base constant. Give all its occurrences one new name. -/
def key : Pattern rank H → Option H
  | .hole p => some p
  | .node .. => none

variable {M : Markers rank} {R : Instance} {P : R.Var → Pattern rank H}
    {k : Nat} {V : Paint rank R k} (ok : LinearExamples.Covers (probes M R V) (inst P))
include ok

theorem recover {x y : R.Var} (eq : key (P x) = key (P y)) : P x = P y := by
  rcases shape ok x with hx | ⟨p,hx⟩ <;> rcases shape ok y with hy | ⟨q,hy⟩ <;>
    rw [hx,hy] at eq ⊢
  · contradiction
  · contradiction
  · exact congrArg _ (Option.some.inj eq)

def project (P : R.Var → Pattern rank H) : R.Var → Pattern binary (Option H) :=
  fun x => hole (key (P x))

theorem project_fresh (diff : Distinguishes R V) : Fresh R.U (project P) := by
  intro x hx
  refine ⟨key (P x),rfl,fun y lt hit => ?_⟩
  exact Fin.ne_of_lt lt (unique ok diff y x (Nat.lt_trans lt hx) hx (recover ok (Eq.symm hit)))

/-- Choose the embedding separately for each completion. Whichever
    Boolean value the new name receives, send that value to the base. -/
theorem simulation {g : R.Var → Tree binary} (m : inst (project P) g) :
    ∃ a, inst P (M.embed a ∘ g) := by
  obtain ⟨θ,e⟩ := m
  refine ⟨θ none,fun h => M.embed (θ none) (θ (some h)),fun x => ?_⟩
  rw [Function.comp_apply,e,project,eval]
  rcases shape ok x with eq | ⟨p,eq⟩
  · rw [eq,eval_lift]
    exact M.embed_base (θ none)
  · rw [eq]; rfl

theorem transfer (diff : Distinguishes R V) (row : Ordinary (R.D rank) (R.C rank) (inst P)) :
    R.Target binary := by
  apply (prefix_patterns R.U two _ _).mpr
  have zero : inst (project P) (fun _ => flag false) := ⟨fun _ => flag false,fun _ => rfl⟩
  refine ⟨_,project P,project_fresh ok diff,fun _ =>
    ⟨⟨_,zero,(premise_iff R _).mpr (fun _ => rfl)⟩,?_⟩⟩
  intro g mem active
  obtain ⟨a,same⟩ := simulation ok mem
  have h := (premise_iff R _).mp active
  have source : Holds (R.D rank) (M.embed a ∘ g) :=
    (premise_iff R _).mpr (fun t => congrArg (M.embed a) (h t))
  have result := (row ()).2 _ same source
  exact (conclusion_iff R _).mpr fun t =>
    M.embed_injective a ((conclusion_iff R _).mp result t)

omit ok

/-- The original binding count now applies in an algebra of two
    constants. Pairwise different input profiles suffice for the row,
    even if one input is always pinned to the base. -/
theorem distinct_iff (M : Markers rank) (diff : Distinguishes R V) :
    Plain (R.D rank) (R.C rank) (probes M R V) ↔ R.Feasible := by
  rw [plain_patterns]
  constructor
  · rintro ⟨H,P,row,cover⟩
    exact Instance.reverse two (fun _ => Nat.zero_le _) (transfer cover diff row)
  · rintro ⟨f,h⟩
    exact ⟨_,_,ordinary M h,probes_covered M h V⟩

theorem probes_iff (sep : Separates M R V) :
    Plain (R.D rank) (R.C rank) (probes M R V) ↔ R.Feasible :=
  distinct_iff M sep.distinct

theorem reverse (yes : target M R) : R.Feasible :=
  (probes_iff (bits_separate M R)).mp yes

theorem reduction (M : Markers rank) (R : Instance) : target M R ↔ R.Feasible :=
  ⟨reverse,forward M⟩

theorem triples (M : Markers rank) (promise : R.Three) : target M R ↔ R.Triples :=
  (reduction M R).trans promise.iff_feasible.symm

end JCA.BitPins
