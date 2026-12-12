import JCA.Words.Model

namespace JCA.Words
variable {A S X H : Type} {rank : S → Nat}

def wires (xs : List X) : List (Wire X) :=
  [.marker false,.marker true] ++ xs.flatMap fun x =>
    [.word x false,.word x true,.aux x false,.aux x true]

def rows (xs : List X) (gs : List (Gate A X)) : List (Row A X) :=
  [.split false,.split true] ++ xs.flatMap controls ++ gs.map Row.test

theorem covers {xs : List X} (all : ∀ x, x ∈ xs) (w : Wire X) : w ∈ wires xs := by
  cases w with
  | marker b => cases b <;> simp [wires]
  | word x b =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨x,all x,by cases b <;> simp⟩
  | aux x b =>
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨x,all x,by cases b <;> simp⟩

theorem wire_count (xs : List X) : (wires xs).length = 2 + 4 * xs.length := by
  unfold wires
  rw [List.length_append]
  congr 1
  induction xs <;> simp_all <;> omega

theorem row_count (xs : List X) (gs : List (Gate A X)) :
    (rows xs gs).length = 2 + 5 * xs.length + gs.length := by
  unfold rows
  rw [List.length_append,List.length_append,List.length_map]
  congr 2
  induction xs <;> simp_all [controls] <;> omega

structure Batch (A X : Type) where
  xs : List X
  cover : ∀ x, x ∈ xs
  gates : List (Gate A X)

namespace Batch
variable (b : Batch (Letter rank) X) (s : Signature rank)

def code := rows b.xs b.gates
abbrev Index := Fin b.code.length

def first : b.Index := ⟨0,by simp [code,row_count]; omega⟩

def D (i : b.Index) := (b.code.get i).premise s
def C (i : b.Index) := (b.code.get i).result s

theorem pattern_iff (P : Wire X → Pattern rank H) :
    Answers (b.D s) (b.C s) (inst P) ↔
      (∀ d, Row.Works s P (.split d)) ∧
      (∀ x r, r ∈ controls x → Row.Works s P r) ∧
      (∀ g ∈ b.gates, Row.Works s P (.test g)) := by
  unfold D C
  rw [Row.answers_iff]
  have get : (∀ i, Row.Works s P (b.code.get i)) ↔ ∀ r ∈ b.code, Row.Works s P r :=
    ⟨fun h r hr => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr; exact h i,
     fun h i => h _ (List.get_mem ..)⟩
  rw [get]
  simp only [code,rows,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map,
    b.cover,forall_const,List.forall_mem_cons,List.forall_mem_nil,and_true]
  rw [and_assoc]
  simp [Bool.forall_bool]

theorem model_iff (σ : X → List (Letter rank)) {m : Bool → H} (diff : m false ≠ m true) :
    Answers (b.D s) (b.C s) (inst (s.model σ m)) ↔ Gate.All σ b.gates := by
  rw [b.pattern_iff]
  exact ⟨fun h g mem => (Row.test_iff s σ diff g).mp (h.2.2 _ mem),
    fun h => ⟨Row.split_ok s σ diff,Row.controls_ok s σ m,
      fun g mem => (Row.test_iff s σ diff g).mpr (h g mem)⟩⟩

theorem canonical (mono : ∀ a, rank a ≤ 1) {P : Wire X → Pattern rank H}
    (h : Answers (b.D s) (b.C s) (inst P)) :
    ∃ m : Bool → H, m false ≠ m true ∧
      ∃ σ, Gate.All σ b.gates ∧ P = s.model σ m := by
  obtain ⟨splits,ctrl,_⟩ := (b.pattern_iff s P).mp h
  obtain ⟨m,diff,σ,rfl⟩ := Row.recover mono splits ctrl
  exact ⟨m,diff,σ,(b.model_iff _ _ diff).mp h,rfl⟩

theorem reduction (mono : ∀ a, rank a ≤ 1) :
    HasAnswer (b.D s) (b.C s) ↔ Gate.Feasible b.gates := by
  rw [answers_are_patterns b.first (covers b.cover)]
  constructor
  · rintro ⟨H,P,ok⟩
    obtain ⟨_,_,σ,h,_⟩ := b.canonical s mono ok
    exact ⟨σ,h⟩
  · rintro ⟨σ,h⟩
    exact ⟨Bool,s.model σ id,(b.model_iff s σ (m := id) (by decide)).mpr h⟩

end Batch
end JCA.Words
