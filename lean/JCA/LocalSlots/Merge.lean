import JCA.LocalSlots.Cap

namespace JCA.LocalSlots.Linear
open Programs Pattern Branching Restricted

variable {S X H B : Type} {r : S → Nat} (P : Program r X) {d : Nat}

def names (r : S → Nat) (syms : Roster S) (d : Nat) :=
  product (Decision.terms r syms.items [()] (d+1))

variable (syms : Roster S)

theorem named (t u : P.Ty) : (cap P d t,cap P d u) ∈ names r syms d := by
  have h (v : P.Ty) : cap P d v ∈ Decision.terms r syms.items [()] (d+1) := by
    rw [Decision.mem_terms syms.complete,Decision.height_iff]
    exact ⟨shallow _ _ _,fun _ _ => List.mem_singleton.mpr rfl⟩
  exact paired (h t) (h u)

def part (i : Bool) (p : Pattern r Unit × Pattern r Unit) := if i then p.2 else p.1

attribute [local instance] Decision.termEq
variable [DecidableEq S]

private def index (xs : List H) [DecidableEq H] (x : H) := xs.idxOf x

private theorem get (xs : List H) [DecidableEq H] (x : H) (m : x ∈ xs) :
    xs[index xs x]? = some x := LocalSlots.lookup _ _ m

private theorem lt (xs : List H) [DecidableEq H] (x : H) (m : x ∈ xs) :
    index xs x < xs.length := List.idxOf_lt_length m

/-- Identify parameters with the same pair of bounded observations.
    Only K must be linear and bounded. All U tests can be arbitrary,
    since identifying parameters shrinks the set of instances. -/
theorem merge (lin : Tests P) (height : Small P d) {q : X → P.Term H} (ok : Accept P q) :
    ∃ c : H → Nat, (∀ y, c y < (names r syms d).length) ∧
      Accept P (fun x => (q x).sub (fun y => hole (c y))) := by
  let θ i := (lower P lin height ok i).choose
  let pair y := (cap P d (θ false y),cap P d (θ true y))
  let ns := names r syms d
  let c y := index ns (pair y)
  have mem (y) : pair y ∈ ns := named P syms _ _
  refine ⟨c,fun y => lt _ _ (mem y),fun i => ⟨?_,?_⟩⟩
  · let η := fun j : Nat =>
      inflate P (part i (ns[j]?.getD (hole (),hole ())))
    have same (y) : η (c y) = inflate P (cap P d (θ i y)) := by
      change inflate P (part i (ns[index ns (pair y)]?.getD _)) = _
      rw [get _ _ (mem y)]
      cases i <;> rfl
    refine ⟨_,⟨η,fun x => ?_⟩,(lower P lin height ok i).choose_spec⟩
    rw [eval_sub]
    exact congr_eval _ (fun y _ => (same y).symm)
  · rintro g ⟨η,e⟩ b eq
    refine (ok i).2 g ⟨fun y => η (c y),fun x => ?_⟩ b eq
    rw [e,eval_sub]
    rfl

/-- The number of public slots is irrelevant to the parameter bound. -/
theorem finite_parameters (lin : Tests P) (height : Small P d) {q : X → P.Term H}
    (ok : Accept P q) :
    ∃ p : X → P.Term (Fin (names r syms d).length), Accept P p := by
  obtain ⟨c,b,good⟩ := merge P syms lin height ok
  let ns := names r syms d
  let q' := fun x => (q x).sub fun y => hole (show Fin ns.length from ⟨c y,b y⟩)
  refine ⟨q',fun i => ⟨?_,?_⟩⟩
  · obtain ⟨g,⟨θ,e⟩,h⟩ := (good i).1
    refine ⟨g,⟨fun j => θ j.val,fun x => ?_⟩,h⟩
    simp only [e,q',eval_sub,eval]
  · rintro g ⟨η,e⟩ u eq
    refine (ok i).2 g ⟨fun y => η ⟨c y,b y⟩,fun x => ?_⟩ u eq
    simp only [e,q',eval_sub,eval]

end JCA.LocalSlots.Linear
