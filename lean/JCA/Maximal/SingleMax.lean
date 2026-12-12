import JCA.Maximal.NoCommon

namespace JCA.Maximal.Single
open Branching
variable {S : Type} {r : S → Nat} (kit : Padding r)

theorem incompatible {m k : Nat} {R T : Public r 3} (ne : m ≠ k)
    (hr : Admissible U (D kit) (C kit) R) (ht : Admissible U (D kit) (C kit) T)
    (a : Above R (inst (Q kit m))) (b : Above T (inst (Q kit k))) :
    Incomparable R T :=
  ⟨fun h => ne (unique_seed kit hr a (h.trans b)),fun h => ne (unique_seed kit ht (h.trans a) b)⟩

theorem no_finite_cover (rs : List (Public r 3))
    (ok : ∀ R ∈ rs, Admissible U (D kit) (C kit) R) :
    ∃ k, ∀ m ≥ k, ∀ R ∈ rs, ¬ Above R (inst (Q kit m)) := by
  induction rs with
  | nil => exact ⟨0,by simp⟩
  | cons R rs ih =>
    obtain ⟨k,h⟩ := ih (fun T m => ok T (.tail _ m))
    by_cases cov : ∃ j, Above R (inst (Q kit j))
    · obtain ⟨j,c⟩ := cov
      refine ⟨k+j+1,?_⟩
      intro m le S mem
      rcases List.mem_cons.mp mem with rfl | t
      · intro larger
        have := unique_seed kit (ok _ (.head _)) c larger
        omega
      · exact h m (by omega) S t
    · refine ⟨k,?_⟩
      intro m le S mem
      rcases List.mem_cons.mp mem with rfl | t
      · exact fun larger => cov ⟨m,larger⟩
      · exact h m le S t

variable [DecidableEq S]

private theorem first_mem {T : Type} {xs : List T} (d : T) (ne : xs ≠ []) :
    xs.headD d ∈ xs := by
  cases xs with
  | nil => contradiction
  | cons => exact .head _

def answer (m : Nat) : Presentation r 3 :=
  (extend U [()] (D kit) (C kit) (a kit) (Q kit m)).headD []

theorem answer_ok (m) :
    Valid U (answer kit m) ∧ IsMax U (D kit) (C kit) (projects (answer kit m)) ∧
    Above (projects (answer kit m)) (inst (Q kit m)) := by
  have cert := extensions U [()] (D kit) (C kit) (a kit) kit.alphabet (fun _ => .head _) (Q kit m)
  have h := first_mem [] (cert.nonempty (valid kit m))
  exact ⟨cert.valid _ h,cert.maximal h,(cert.sound _ h).2⟩

def stronger (m : Nat) : Presentation r 3 :=
  (Uniform.extend U [()] (D kit) (C kit) (a kit) (Q kit m)).headD []

theorem stronger_ok (m) :
    Uniform.Success U (D kit) (C kit) (stronger kit m) ∧
    Uniform.IsMax U (D kit) (C kit) (projects (stronger kit m)) ∧
    Above (projects (stronger kit m)) (inst (Q kit m)) := by
  have cert := Uniform.extensions U [()] (D kit) (C kit) (a kit) (Q kit m)
    kit.alphabet (fun _ => .head _)
  obtain ⟨_,h,_⟩ := cert.complete _ (uniform kit m) (.refl _)
  exact cert.sound _ (first_mem [] (List.ne_nil_of_mem h))

/-- Computable infinite antichain under ordinary existential activation. -/
theorem infinite {m k : Nat} (ne : m ≠ k) :
    Incomparable (projects (answer kit m)) (projects (answer kit k)) := by
  obtain ⟨_,hm,a⟩ := answer_ok kit m
  obtain ⟨_,hk,b⟩ := answer_ok kit k
  exact incompatible kit ne hm.1 hk.1 a b

/-- Computable infinite antichain even with activation at every private
    input. One nullary symbol and one binary symbol suffice. -/
theorem infinite_uniform {m k : Nat} (ne : m ≠ k) :
    Incomparable (projects (stronger kit m)) (projects (stronger kit k)) := by
  obtain ⟨_,hm,a⟩ := stronger_ok kit m
  obtain ⟨_,hk,b⟩ := stronger_ok kit k
  exact incompatible kit ne (Uniform.ordinary hm.1) (Uniform.ordinary hk.1) a b

def smallest : Padding Binary.Signature.arity := ⟨false,true,rfl,by decide⟩

theorem smallest_infinite {m k : Nat} (ne : m ≠ k) :
    Incomparable (projects (stronger smallest m)) (projects (stronger smallest k)) :=
  infinite_uniform smallest ne

end JCA.Maximal.Single
