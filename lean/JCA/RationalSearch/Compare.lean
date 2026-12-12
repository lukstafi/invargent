import JCA.RationalSearch.Probe

namespace JCA.RationalSearch.Program
open Merge
variable {S : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (P : Program rank n) (A : Alphabet S)

def cache {T : Type} (f : Fin n → T) :=
  let a := Vector.ofFn f
  fun i : Fin n => a[i.val]

theorem cache_eq {T : Type} (f : Fin n → T) : cache f = f := by
  funext i
  exact Vector.getElem_ofFn i.isLt

def testAt (t : Table n) :=
  let ok := P.rows.all fun a => P.rows.all fun b =>
    decide (t a.out = t b.out → a.head = b.head)
  ok && (P.asked.all (fun p => t p.1 == t p.2) ||
    (let a := Vector.ofFn fun i =>
       (P.rows.find? (fun r => decide (t r.out = i))).map fun r =>
         (⟨r.head,t ∘ r.args⟩ : Layer rank n)
     let info := fun i : Fin n => a[i.val]
     (probes A n).all fun β =>
       let δ : Graph rank n := fun i => (info i).getD ⟨β i,fun _ => i⟩
       let eq := bisim δ
       P.asked.all fun p => decide ((t p.1,t p.2) ∈ eq)))

def check :=
  let a := Vector.ofFn P.cls
  P.testAt A (fun i => a[i.val])

theorem check_iff : P.check A = true ↔ P.Good := by
  change P.testAt A (cache P.cls) = true ↔ _
  rw [cache_eq]
  unfold testAt
  simp only [Vector.getElem_ofFn]
  change (P.compatible && (P.asked.all (fun p => P.cls p.1 == P.cls p.2) ||
    (probes A n).all fun β => P.asked.all fun p =>
      decide ((P.cls p.1,P.cls p.2) ∈ bisim (P.graph β)))) = true ↔ _
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,beq_iff_eq,
    decide_eq_true_eq,bisim_iff]
  constructor
  · rintro ⟨ok,test⟩
    refine ⟨⟨_,P.model ok (fun _ => A.a)⟩,?_⟩
    intro z h p m
    rw [← h.respects p.1,← h.respects p.2]
    rcases test with same | probe
    · exact congrArg z (same p m)
    · exact P.reflect A h (fun β mem => probe β mem p m)
  · rintro ⟨⟨z,sat⟩,all⟩
    have ok := P.compatible_of_model sat
    exact ⟨ok,.inr fun β _ p m => all _ (P.model ok β) p m⟩

end JCA.RationalSearch.Program
