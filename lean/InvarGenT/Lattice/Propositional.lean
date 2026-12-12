import InvarGenT.Lattice.Pairs

namespace InvarGenT.Lattice
open Symbolic SortModel
variable {p : Order}

def propositional (p : Order) : SortModel where
  V := Bool
  base := false
  World := p.World
  coord w := w.val.getMsbD
  Op := Order.Op
  op
    | .join => Bool.or
    | .meet => Bool.and
  le x y := x → y
  antisymm _ _ h g := Bool.eq_iff_iff.mpr ⟨h,g⟩
  refl _ h := h

def propTest (w : p.World) (ρ : Name → Bool) : Test (propositional p) → Bool
  | .le l r => !(l.eval w ρ : Bool) || r.eval w ρ
  | .eq l r => l.eval w ρ == r.eval w ρ

def engine (p : Order) : Finite (propositional p).language where
  worlds := p.worlds
  cover := p.covers
  values _ := [false,true]
  full _ b := by change b ∈ [false,true]; cases b <;> simp
  test := propTest
  correct w ρ a := by
    cases a with
    | eq => exact beq_iff_eq
    | le l r =>
      let x : Bool := l.eval w ρ
      let y : Bool := r.eval w ρ
      change (!x || y) = true ↔ (x → y)
      cases x <;> cases y <;> decide

def Tree.boolean : Tree p → Term (propositional p)
  | .name x => .var x
  | .gen i => .const i
  | .top => .lit true
  | .bot => .lit false
  | .meet l r => .app Order.Op.meet l.boolean r.boolean
  | .join l r => .app Order.Op.join l.boolean r.boolean

theorem Tree.boolean_eq (v : Point p) (t : Tree p) :
    t.boolean.eval v.w v.env = v.val t := by
  induction t with
  | join l r ih jh | meet l r ih jh => rw [boolean,Term.eval,ih,jh]; rfl
  | _ => rfl

def Edge.boolean (e : Edge p) : Test (propositional p) := .le e.left.boolean e.right.boolean

theorem Edge.boolean_iff (v : Point p) (e : Edge p) :
    Test.holds v.w v.env e.boolean ↔ e.holds v.atBit v.env := by
  rw [boolean,Test.holds,Tree.boolean_eq v,Tree.boolean_eq v]
  rfl

def feasible (es : List (Edge p)) :=
  (engine p).model (Form.conj (es.map fun e => Form.atom e.boolean))

theorem feasible_iff (es : List (Edge p)) : feasible es ↔ ∃ v : Point p, v.satisfies es := by
  rw [feasible,Finite.model_iff]
  simp only [Form.holds_conj,List.forall_mem_map]
  constructor
  · rintro ⟨w,ρ,h⟩
    exact ⟨⟨w,ρ⟩,fun e m => (e.boolean_iff _).mp (h e m)⟩
  · rintro ⟨v,h⟩
    exact ⟨v.w,v.env,fun e m => (e.boolean_iff v).mpr (h e m)⟩

def refute (es : List (Edge p)) (e : Edge p) :=
  !(engine p).valid (.imp (es.map Edge.boolean) (.atom e.boolean))

theorem refute_iff (es : List (Edge p)) (e : Edge p) : refute es e ↔ Pair.Refutes es e := by
  rw [refute,Bool.not_eq_true',Bool.eq_false_iff,Ne,Finite.valid_iff]
  simp only [Form.holds_imp,atoms,List.forall_mem_map]
  constructor
  · intro no
    obtain ⟨w,h⟩ := Classical.not_forall.mp no
    obtain ⟨ρ,h⟩ := Classical.not_forall.mp h
    obtain ⟨pre,miss⟩ := Classical.not_imp.mp h
    let v : Point p := ⟨w,ρ⟩
    exact ⟨v,fun t m => (t.boolean_iff v).mp (pre t m),fun q => miss ((e.boolean_iff v).mpr q)⟩
  · rintro ⟨v,h,miss⟩ all
    exact miss ((e.boolean_iff v).mp (all v.w v.env
      (fun t m => (t.boolean_iff v).mpr (h t m))))

end InvarGenT.Lattice
