import JCA.Repeated.Numbering
import JCA.Repeated.UniversalPlain

namespace JCA.Repeated
open LinearExamples Branching

namespace CM2

def unary (n : Nat) : Point := ⟨0,n,0⟩

/-- A machine recognizes a set by terminating precisely on its members.
    Its initial counters hold the input number and zero. -/
def Recognizable (L : Nat → Prop) := ∃ M, ∀ n, Terminates M (unary n) ↔ L n

end CM2

namespace Universal
open CM2

def self (n : Nat) : Instance := (CM2.decode n,unary n)

/-- The positive slices include every CM2 domain. The negative diagonal
    is not a CM2 domain. Both statements concern the same fixed question. -/
def Lower (question : Instance → Prop) :=
  (∀ L, Recognizable L → ∃ M : Code, ∀ n, question (M,unary n) ↔ L n) ∧
  ¬ Recognizable (fun n => ¬ question (self n))

theorem diagonal {question : Instance → Prop} (ok : ∀ x, question x ↔ accepts x) :
    Lower question := by
  constructor
  · rintro L ⟨M,h⟩
    exact ⟨M,fun n => (ok _).trans (h n)⟩
  · rintro ⟨M,h⟩
    have no := h (serial M)
    change Terminates M (unary (serial M)) ↔ ¬ question (self (serial M)) at no
    rw [ok,self,roundtrip] at no
    exact iff_not_self no

variable {S : Type} {r : S → Nat} (P : Padding r)

include P in
theorem prefix_lower :
    ∃ p, ∃ F : Template Instance r p,
      Lower (fun x => Prefix (Repeated.U 6 p) F.premise (F.conclusion x) [F.exampleTree]) ∧
        ∀ x, F.Shape x ∧ F.Split x := by
  obtain ⟨p,F,h⟩ := fixed P
  exact ⟨p,F,diagonal (fun x => (h x.1 x.2).1),fun x => (h x.1 x.2).2⟩

include P in
theorem plain_lower :
    ∃ F : Pair Instance r, F.Correct accepts ∧
      Lower (fun x => HasAnswer (branches F.d F.e) (branches (F.q x) F.c)) ∧
      Lower (fun x => HasAnswer (branches F.d F.h) (branches (F.q x) [])) ∧
      ∃ a : F.V → Pattern r F.V, Lower (fun x => Plain F.d (F.q x) [a]) := by
  obtain ⟨F,h,a,ok⟩ := fixed_plain P
  exact ⟨F,h,diagonal (fun x => (h.2.2.2.2 x).2.1),diagonal (fun x => (h.2.2.2.2 x).2.2),
    a,diagonal (fun x => ok x.1 x.2)⟩

end Universal
end JCA.Repeated
