import JCA.LowerRun.Draw

namespace JCA.LowerRun
open Words
variable {S H : Type} {rank : S → Nat} {n : Nat}

def Accepts (R : Relation rank (Fin n)) (p : Pair rank n) :=
  (∃ g, R g ∧ Holds p.1 g) ∧ ∀ g, R g → Holds p.1 g → Holds p.2 g

theorem array_iff (ps : List (Pair rank n)) (R : Relation rank (Fin n)) :
    let p := Instance.ofList n ps
    Answers p.D p.C R ↔ ∀ x ∈ ps, Accepts R x := by
  change (∀ i : Fin ps.toArray.size, Accepts R ps.toArray[i]) ↔ _
  constructor
  · intro h x m
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
    exact h ⟨i,lt⟩
  · intro h i
    exact h _ (List.getElem_mem ..)

variable (s : Signature rank)

theorem draw_iff (P : Fin (width n) → Pattern rank H) (r : Row (Letter rank) (Fin n)) :
    Accepts (inst P) (draw s r) ↔ Row.Works s (P ∘ position) r := by
  simp only [Accepts,draw_eq,holds_map,value,Pattern.eval]
  constructor
  · rintro ⟨⟨_,⟨θ,h⟩,pre⟩,rel⟩
    rw [funext h] at pre
    exact ⟨⟨θ,pre⟩,fun σ => rel _ ⟨σ,fun _ => rfl⟩⟩
  · rintro ⟨⟨θ,pre⟩,rel⟩
    refine ⟨⟨_,⟨θ,fun _ => rfl⟩,pre⟩,?_⟩
    rintro _ ⟨σ,h⟩
    rw [funext h]
    exact rel σ

def materialize (b : Batch (Letter rank) (Fin n)) :=
  Instance.ofList (width n) (b.code.map (draw s))

theorem materialize_pattern (b : Batch (Letter rank) (Fin n))
    (P : Fin (width n) → Pattern rank H) :
    Answers (materialize s b).D (materialize s b).C (inst P) ↔
      Answers (b.D s) (b.C s) (inst (P ∘ position)) := by
  apply (array_iff (b.code.map (draw s)) (inst P)).trans
  rw [List.forall_mem_map]
  simp only [draw_iff]
  unfold Batch.D Batch.C
  rw [Row.answers_iff]
  exact ⟨fun h i => h _ (List.get_mem ..),
    fun h r m => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m; exact h i⟩

theorem height (b : Batch (Letter rank) (Fin n)) :
    (materialize s b).rows.size = 2 + 5*b.xs.length + b.gates.length := by
  simp [materialize,Instance.ofList,Batch.code,row_count]

theorem materialize_iff (b : Batch (Letter rank) (Fin n)) :
    HasAnswer (materialize s b).D (materialize s b).C ↔ HasAnswer (b.D s) (b.C s) := by
  classical
  let first : Fin (materialize s b).rows.size := ⟨0,by rw [height]; omega⟩
  rw [answers_are_patterns first covered,answers_are_patterns b.first (covers b.cover)]
  constructor
  · rintro ⟨H,P,ok⟩
    exact ⟨_,_,(materialize_pattern s b P).mp ok⟩
  · rintro ⟨H,P,ok⟩
    let old (i : Fin (width n)) : Wire (Fin n) :=
      if h : ∃ w, position w = i then h.choose else .marker false
    have inverse (w : Wire (Fin n)) : old (position w) = w := by
      have yes : ∃ x, position x = position w := ⟨w,rfl⟩
      rw [show old (position w) = yes.choose from dif_pos yes]
      exact position_inj yes.choose_spec
    refine ⟨_,P ∘ old,(materialize_pattern s b _).mpr ?_⟩
    rwa [show (P ∘ old) ∘ position = P from funext fun w => congrArg P (inverse w)]

end JCA.LowerRun
