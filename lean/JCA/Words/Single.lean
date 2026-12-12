import JCA.Words.Anchor
import JCA.Words.Written

namespace JCA.Words.Single

variable {S X H : Type} {rank : S → Nat}
  (b : Batch (Letter rank) X) (s : Signature rank)

def body := b.xs.flatMap controls ++ b.gates.map Row.test

abbrev Index := (Bool × Bool) ⊕ Fin (body b).length

def reflEq : Eqn rank (Wire X) := ⟨.hole (.marker false),.hole (.marker false)⟩

def left : Index b → Eqn rank (Wire X)
  | .inl (d,link) => anchor s d link
  | .inr i => ((body b).get i |>.premise s).headD reflEq

def right : Index b → Eqn rank (Wire X)
  | .inl _ => reflEq
  | .inr i => ((body b).get i |>.result s).headD reflEq

def D (i : Index b) := [left b s i]
def C (i : Index b) := [right b s i]

theorem body_iff (prop : Row (Letter rank) X → Prop) :
    (∀ i, prop ((body b).get i)) ↔
      (∀ x r, r ∈ controls x → prop r) ∧ ∀ g ∈ b.gates, prop (.test g) := by
  have get : (∀ i, prop ((body b).get i)) ↔ ∀ r ∈ body b, prop r :=
    ⟨fun h r hr => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr; exact h i,
     fun h i => h _ (List.get_mem ..)⟩
  rw [get]
  simp only [body,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,b.cover,forall_const]

private theorem narrow (i : Fin (body b).length) :
    (((body b).get i).premise s).length ≤ 1 ∧ (((body b).get i).result s).length ≤ 1 := by
  suffices ∀ j : Fin (body b).length,
      (((body b).get j).premise s).length ≤ 1 ∧ (((body b).get j).result s).length ≤ 1 from this i
  apply (body_iff b (fun r => (r.premise s).length ≤ 1 ∧ (r.result s).length ≤ 1)).mpr
  constructor
  · simp [controls,Row.premise,Row.result]
  · intro g _
    cases g <;> simp [Row.premise,Row.result]

private theorem pad {d : Constraint rank (Wire X)} (len : d.length ≤ 1) (g : Wire X → Tree rank) :
    Holds [d.headD reflEq] g ↔ Holds d g := by
  match d with
  | [] => simp [Holds,reflEq]
  | [_] => rfl
  | _ :: _ :: _ => simp at len

theorem pattern_iff (P : Wire X → Pattern rank H) :
    Answers (D b s) (C b s) (inst P) ↔ Answers (b.D s) (b.C s) (inst P) := by
  have separate :
      Answers (D b s) (C b s) (inst P) ↔
      (∀ d link, ∃ g, inst P g ∧ Holds [anchor s d link] g) ∧
      Answers (fun i => ((body b).get i).premise s)
        (fun i => ((body b).get i).result s) (inst P) := by
    have empty (g : Wire X → Tree rank) : Holds [reflEq] g := by simp [Holds,reflEq]
    simp only [Answers,D,C,Sum.forall,Prod.forall,left,right,empty,implies_true,and_true,
      pad (narrow b s _).1,pad (narrow b s _).2]
  rw [separate,anchor_iff,Row.answers_iff,body_iff,Batch.pattern_iff]

theorem answer_iff : HasAnswer (D b s) (C b s) ↔ HasAnswer (b.D s) (b.C s) := by
  rw [answers_are_patterns (.inl (false,false)) (covers b.cover),
    answers_are_patterns b.first (covers b.cover)]
  simp only [pattern_iff]

theorem size (i : Index b) :
    (D b s i).length = 1 ∧ (C b s i).length = 1 ∧
      Colouring.written (D b s i) ≤ 3 ∧ Colouring.written (C b s i) ≤ 3 := by
  refine ⟨rfl,rfl,?_⟩
  cases i with
  | inl pair =>
    obtain ⟨d,link⟩ := pair
    cases link <;> simp [D,C,left,right,anchor,reflEq,Colouring.written,Colouring.size,
      base_size,step_size]
  | inr j =>
    simp only [D,C,left,right]
    cases (body b).get j with
    | test g =>
      cases g <;> simp [Row.premise,Row.result,reflEq,Colouring.written,Colouring.size,
        step_size]
    | _ =>
      simp [Row.premise,Row.result,reflEq,Colouring.written,Colouring.size,base_size,step_size]

theorem count (es : System (Letter rank) X) :
    4 + (body (compile es)).length =
      4 + 11 * letters es + 16 * variables es + 23 * es.length := by
  have := (compile_count es).2
  simp only [body,Batch.code,rows,List.length_append,List.length_cons,List.length_nil] at this ⊢
  omega

theorem reduction (mono : ∀ a, rank a ≤ 1) (es : System (Letter rank) X) :
    HasAnswer (D (compile es) s) (C (compile es) s) ↔ Solvable es :=
  (answer_iff _ s).trans (Words.reduction s mono es)

theorem three_sat (mono : ∀ a, rank a ≤ 1) (cs : ThreeSAT.Formula X) :
    let out := compile (ThreeSAT.encode s.g cs)
    HasAnswer (D out s) (C out s) ↔ ThreeSAT.Sat cs :=
  (answer_iff _ s).trans (ThreeSAT.jca_reduction s mono cs)

end JCA.Words.Single
