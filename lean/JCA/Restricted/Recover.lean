import JCA.Restricted.Enlarge
import JCA.Maximal.Join
import JCA.Restricted.Check

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable {A : Spec X Y} [DecidableEq X] [DecidableEq Y]

local notation "P" => A.program
local notation "T" => A.program.Ty

variable {Q : A.Public → A.program.Term H} (ok : A.Fits (inst Q))

open Maximal

abbrev Pair (A : Spec X Y) :=
  Disagreement A.program.rank Empty Empty

def pair (g h : T) : (P).Term A.Pair := lgg (lift g) (lift h)

theorem pair_lemma {Z : Type} (p : (P).Term Z) (g h : Z → T) :
    pair (p.eval g) (p.eval h) = p.sub (fun z => pair (g z) (h z)) := by
  have sub (θ : Z → T) : (lift (p.eval θ) : (P).Term Empty) = p.sub (fun z => lift (θ z)) := by
    induction p <;> simp_all [eval,lift,Pattern.sub]
  rw [pair,sub,sub,lgg_sub]
  rfl

def canonical (A : Spec X Y) (g h : X → A.program.Ty) :=
  fun x => pair (A := A) (g x) (h x)

theorem witnesses (A : Spec X Y) (g h : X → A.program.Ty) :
    inst (A.canonical g h) g ∧ inst (A.canonical g h) h := by
  constructor
  · refine ⟨fun p => p.1.eval Empty.elim,fun x => ?_⟩
    rw [← eval_sub _ Prod.fst]
    simp only [canonical,pair,(lgg_spec _ _).1,eval_lift]
  · refine ⟨fun p => p.2.eval Empty.elim,fun x => ?_⟩
    rw [← eval_sub _ Prod.snd]
    simp only [canonical,pair,(lgg_spec _ _).2,eval_lift]

include ok

theorem example_at (i : Bool) :
    ∃ b θ, (∀ x, A.main i b x = (Q (.inl x)).eval θ) ∧
      ∀ v : A.Gate, (A.old v.val).eval b = (Q (.inr (.inl v))).eval θ := by
  obtain ⟨u,t,h⟩ := (ok i).1
  have fix := (validate ok h).1
  rw [fix] at h
  obtain ⟨θ,e⟩ := h
  exact ⟨_,θ,fun x => (A.read_main _ _ t x).symm.trans (e _),fun v => e (.inr (.inl v))⟩

/-- Once the data and gate columns agree with a full assignment, the
    two ports can both be set to that assignment's marker. -/
theorem fill (i : Bool) (b : Y → T) (θ : H → T)
    (old : ∀ x, A.main i b x = (Q (.inl x)).eval θ)
    (gate : ∀ v : A.Gate, (A.old v.val).eval b = (Q (.inr (.inl v))).eval θ) :
    A.Check i b := by
  obtain ⟨x,h⟩ := bare ok i
  let t := A.marker i (A.full b)
  obtain ⟨ρ,set,_,same⟩ := overwrite ok h θ t
  have hit : inst Q (A.read i (A.full b) t) := by
    refine ⟨ρ,?_⟩
    rintro (x|v|j)
    · exact (A.read_main i b _ x).trans ((old x).trans (same (.inl x)).symm)
    · exact (gate v).trans (same (.inr v)).symm
    change A.read i (A.full b) t (A.port j) = (Q (A.port j)).eval ρ
    rcases (show j = i ∨ j = !i by cases j <;> cases i <;> simp) with rfl | rfl
    · rw [test,h,eval,set]
    · rw [fixed,← tied ok,h,eval,set]
  exact (validate ok hit).2

/-- Anti-unification preserves every common gate definition. Replaying
    a match of the old columns recreates all the gates at once. -/
theorem recover : ∃ q : X → (P).Term A.Pair, A.Accepts (inst q) := by
  obtain ⟨b,θ,e,f⟩ := example_at ok false
  obtain ⟨c,ρ,h,k⟩ := example_at ok true
  let q := A.canonical (A.main false b) (A.main true c)
  have both := A.witnesses (A.main false b) (A.main true c)
  refine ⟨q,fun i => ⟨?_,?_⟩⟩
  · cases i
    · exact ⟨_,both.1⟩
    · exact ⟨_,both.2⟩
  · rintro d ⟨μ,matchQ⟩
    let η (x : H) := (pair (θ x) (ρ x)).eval μ
    apply fill ok i d η
    · intro x
      rw [matchQ]
      unfold q canonical
      rw [e,h,pair_lemma,eval_sub]
    · intro v
      have same (y : Y) : d y = (pair (A := A) (b y) (c y)).eval μ := by
        have eq := matchQ (A.copy y)
        simp only [q,canonical,known] at eq
        exact eq
      rw [funext same,← eval_sub,← pair_lemma,f,k,pair_lemma,eval_sub]

end Spec
end JCA.Restricted.Shallow
