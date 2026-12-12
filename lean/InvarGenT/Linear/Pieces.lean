import InvarGenT.Linear.Goals

namespace InvarGenT.Linear
open Indexed

/-- Each alternative records its branch condition and, when affine,
    the selected value. An unsupported value leaves its guard intact. -/
structure Piece where
  guard : Rows
  value : Option Row
deriving Repr

namespace Piece

def Represents (ρ : Val) (n : Int) (c : Piece) :=
  Satisfies ρ c.guard ∧ ∀ r, c.value = some r → r.eval ρ = n

def unknown : Piece := ⟨[],none⟩

theorem unknown_ok (ρ : Val) (n : Int) : Represents ρ n unknown := by
  simp [unknown,Represents,Satisfies]

def limit (cs : List Piece) : List Piece :=
  if cs.length ≤ 64 then cs else [unknown]

theorem limit_ok {ρ : Val} {n : Int} {cs : List Piece}
    (h : ∃ c ∈ cs, Represents ρ n c) : ∃ c ∈ limit cs, Represents ρ n c := by
  unfold limit
  split
  · exact h
  · exact ⟨_,.head _,unknown_ok ρ n⟩

/-- The first alternative takes the tie. The other uses exact integer
    negation, so equal values cannot select two different witnesses. -/
def combine (op : Indexed.Op) (a b : Piece) : List Piece :=
  let cond := a.guard ++ b.guard
  match a.value,b.value with
  | some x, some y =>
    match op with
    | .min => [⟨y.sub x :: cond,some x⟩,⟨(y.sub x).negate :: cond,some y⟩]
    | .max => [⟨y.sub x :: cond,some y⟩,⟨(y.sub x).negate :: cond,some x⟩]
    | _ => [⟨cond,operation op x y⟩]
  | _,_ => [⟨cond,none⟩]

theorem combine_ok {ρ : Val} {m n : Int} {a b : Piece}
    (ha : Represents ρ m a) (hb : Represents ρ n b) (op : Indexed.Op) :
    ∃ c ∈ combine op a b, Represents ρ (integers.op op m n) c := by
  have pre := (append_sat ..).mpr (And.intro ha.1 hb.1)
  unfold combine
  dsimp only
  split
  · rename_i x y ex ey
    have hx := ha.2 x ex
    have hy := hb.2 y ey
    have comp : (y.sub x).Holds ρ ↔ m ≤ n := by
      rw [Row.Holds,Row.eval_sub,hx,hy]
      omega
    cases op with
    | min =>
      by_cases h : m ≤ n
      · refine ⟨_,.head _,(cons_sat ..).mpr ⟨comp.mpr h,pre⟩,?_⟩
        intro r e
        cases e
        exact hx.trans (Int.min_eq_left h).symm
      · refine ⟨_,.tail _ (.head _),(cons_sat ..).mpr
            ⟨(Row.holds_negate ..).mpr (mt comp.mp h),pre⟩,?_⟩
        intro r e
        cases e
        exact hy.trans (Int.min_eq_right (by omega)).symm
    | max =>
      by_cases h : m ≤ n
      · refine ⟨_,.head _,(cons_sat ..).mpr ⟨comp.mpr h,pre⟩,?_⟩
        intro r e
        cases e
        exact hy.trans (Int.max_eq_right h).symm
      · refine ⟨_,.tail _ (.head _),(cons_sat ..).mpr
            ⟨(Row.holds_negate ..).mpr (mt comp.mp h),pre⟩,?_⟩
        intro r e
        cases e
        exact hx.trans (Int.max_eq_left (by omega)).symm
    | add | sub | mul =>
      refine ⟨_,.head _,pre,?_⟩
      intro r e
      subst m n
      exact operation_sound e ρ
  · exact ⟨_,.head _,pre,by intros; contradiction⟩

def expand : Indexed.Num → List Piece
  | .lit n => [⟨[],some (Row.lit n)⟩]
  | .const _ => [⟨[],some (Row.lit 0)⟩]
  | .var x => [⟨[],some (Row.var x)⟩]
  | .app op a b =>
    let left := expand a
    let right := expand b
    limit (left.flatMap fun i => right.flatMap fun j => combine op i j)

theorem covers (ρ : Val) (t : Indexed.Num) :
    ∃ c ∈ expand t, Represents ρ (val ρ t) c := by
  induction t with
  | lit n | const n =>
    refine ⟨_,.head _,by simp [Satisfies],?_⟩
    intro r e
    cases e
    exact Row.eval_lit ..
  | var x =>
    refine ⟨_,.head _,by simp [Satisfies],?_⟩
    intro r e
    cases e
    exact Row.eval_var ..
  | app op a b ih jh =>
    obtain ⟨x,mx,hx⟩ := ih
    obtain ⟨y,my,hy⟩ := jh
    obtain ⟨c,m,h⟩ := combine_ok hx hy op
    apply limit_ok
    exact ⟨c,List.mem_flatMap.mpr ⟨x,mx,List.mem_flatMap.mpr ⟨y,my,m⟩⟩,h⟩

end Piece
end InvarGenT.Linear
