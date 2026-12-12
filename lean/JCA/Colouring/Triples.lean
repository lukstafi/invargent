import JCA.Colouring.Base

/- Three early inputs suffice. The graph first becomes a family of
   triples that must each contain exactly one true bit. -/
namespace JCA.Colouring

abbrev Test (k : Nat) := Fin 3 → Fin k
abbrev Family (k : Nat) := List (Test k)

def exactlyOne (bits : Fin 3 → Bool) :=
  ∃ j : Fin 3, ∀ i : Fin 3, bits i = decide (i = j)

def Satisfiable {k : Nat} (T : Family k) :=
  ∃ assignment : Fin k → Bool, ∀ p ∈ T, exactlyOne (fun i => assignment (p i))

namespace Triples
variable {n m : Nat} (G : Graph n m)

/-- Three bits per vertex encode its colour. Three more per edge
    supply the slack in the three inequalities forbidding equal colours. -/
def bit (m : Nat) (v : Fin n) (i : Fin 3) : Fin (3*n + 3*m) :=
  ⟨3*v.val + i.val,by omega⟩

def slack (n : Nat) (e : Fin m) (i : Fin 3) : Fin (3*n + 3*m) :=
  ⟨3*n + 3*e.val + i.val,by omega⟩

def edge (e : Fin m) (i : Fin 3) : Test (3*n + 3*m)
  | 0 => bit m (G.src e) i
  | 1 => bit m (G.dst e) i
  | 2 => slack n e i

def tests : Family (3*n + 3*m) :=
  (indices n).map (bit m) ++ (indices m).flatMap (fun e => (indices 3).map (edge G e))

theorem count : (tests G).length = n + 3*m := by
  have eq (es : List (Fin m)) :
      (es.flatMap (fun e => (indices 3).map (edge G e))).length = 3 * es.length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,length_indices,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  simp only [tests,List.length_append,List.length_map,eq,length_indices]

theorem vertices (v : Fin n) : bit m v ∈ tests G :=
  List.mem_append_left _ (List.mem_map.mpr ⟨v,mem_indices _,rfl⟩)

theorem edges (e : Fin m) (i : Fin 3) : edge G e i ∈ tests G :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨e,mem_indices _,List.mem_map.mpr ⟨i,mem_indices _,rfl⟩⟩)

theorem sound (sat : Satisfiable (tests G)) : G.Colourable := by
  obtain ⟨a,ok⟩ := sat
  have vertex (v) := ok _ (vertices G v)
  let c := fun v => (vertex v).choose
  have chosen (v) : a (bit m v (c v)) = true :=
    ((vertex v).choose_spec (c v)).trans (decide_eq_true rfl)
  refine ⟨c,?_⟩
  intro e eq
  obtain ⟨j,h⟩ := ok _ (edges G e (c (G.src e)))
  have first : a (bit m (G.src e) (c (G.src e))) = decide ((0 : Fin 3) = j) := h 0
  have second : a (bit m (G.dst e) (c (G.src e))) = decide ((1 : Fin 3) = j) := h 1
  rw [chosen] at first
  rw [eq,chosen] at second
  have one := of_decide_eq_true first.symm
  have two := of_decide_eq_true second.symm
  omega

def assign (c : Fin n → Fin 3) (l : Fin (3*n+3*m)) : Bool :=
  if h : l.val < 3*n then
    decide (l.val % 3 = (c ⟨l.val / 3,by omega⟩).val)
  else
    let e : Fin m := ⟨l.val / 3 - n,by have := l.isLt; omega⟩
    decide (l.val % 3 ≠ (c (G.src e)).val ∧ l.val % 3 ≠ (c (G.dst e)).val)

theorem assigns_bit (c : Fin n → Fin 3) (v : Fin n) (i : Fin 3) :
    assign G c (bit m v i) = decide (i = c v) := by
  rw [assign,dif_pos (show (bit m v i).val < 3*n by simp only [bit]; omega)]
  have eq (lt : (bit m v i).val / 3 < n) :
      (⟨(bit m v i).val / 3,lt⟩ : Fin n) = v := by apply Fin.ext; simp only [bit]; omega
  have rem : (bit m v i).val % 3 = i.val := by simp only [bit]; omega
  simp [eq,rem,Fin.ext_iff]

theorem assigns_slack (c : Fin n → Fin 3) (e : Fin m) (i : Fin 3) :
    assign G c (slack n e i) = decide (i ≠ c (G.src e) ∧ i ≠ c (G.dst e)) := by
  rw [assign,dif_neg (show ¬ (slack n e i).val < 3*n by simp only [slack]; omega)]
  have eq (lt : (slack n e i).val / 3 - n < m) :
      (⟨(slack n e i).val / 3 - n,lt⟩ : Fin m) = e := by
    apply Fin.ext; simp only [slack]; omega
  have rem : (slack n e i).val % 3 = i.val := by simp only [slack]; omega
  simp [eq,rem,Fin.ext_iff]

private theorem one_of_three (x y : Fin 3) (ne : x ≠ y) (i : Fin 3) (a : Fin 3 → Bool)
    (left : a 0 = decide (i = x)) (right : a 1 = decide (i = y))
    (other : a 2 = decide (i ≠ x ∧ i ≠ y)) : exactlyOne a := by
  have cases3 (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  by_cases hi : i = x
  · subst i
    refine ⟨0,fun j => ?_⟩
    rcases cases3 j with rfl | rfl | rfl <;> simp [left,right,other,ne]
  by_cases hj : i = y
  · refine ⟨1,fun j => ?_⟩
    rcases cases3 j with rfl | rfl | rfl <;> simp [left,right,other,hi,hj,Ne.symm ne]
  · refine ⟨2,fun j => ?_⟩
    rcases cases3 j with rfl | rfl | rfl <;> simp [left,right,other,hi,hj]

theorem complete (ok : G.Colourable) : Satisfiable (tests G) := by
  obtain ⟨c,proper⟩ := ok
  refine ⟨assign G c,?_⟩
  intro p mem
  rcases List.mem_append.mp mem with vertex | item
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp vertex
    exact ⟨c v,assigns_bit G c v⟩
  · obtain ⟨e,_,inRow⟩ := List.mem_flatMap.mp item
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inRow
    exact one_of_three _ _ (proper e) i _ (assigns_bit G c _ _) (assigns_bit G c _ _)
      (assigns_slack G c e i)

theorem reduction : Satisfiable (tests G) ↔ G.Colourable := ⟨sound G,complete G⟩

end Triples
end JCA.Colouring
