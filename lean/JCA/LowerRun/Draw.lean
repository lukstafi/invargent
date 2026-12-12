import JCA.LowerRun.Instance
import JCA.Words.Written

namespace JCA.LowerRun
open Words

variable {S : Type} {rank : S → Nat} {n : Nat}

/-- First the two markers, then four consecutive coordinates for each
    word index. The two copies are followed by their auxiliaries. -/
def width (n : Nat) := 2 + 4*n

def position : Wire (Fin n) → Fin (width n)
  | .marker false => ⟨0,by unfold width; omega⟩
  | .marker true => ⟨1,by unfold width; omega⟩
  | .word x false => ⟨4*x.val + 2,by unfold width; omega⟩
  | .word x true => ⟨4*x.val + 3,by unfold width; omega⟩
  | .aux x false => ⟨4*x.val + 4,by unfold width; omega⟩
  | .aux x true => ⟨4*x.val + 5,by unfold width; omega⟩

theorem position_inj {i j : Wire (Fin n)} (h : position i = position j) : i = j := by
  have eq := congrArg Fin.val h
  cases i <;> rename_i b <;> cases b <;> cases j <;>
    rename_i d <;> cases d <;> simp only [position] at eq <;> simp <;> omega

def value (w : Wire (Fin n)) : Pattern rank (Fin (width n)) := .hole (position w)

variable (s : Signature rank)

/-- Straight-line output templates. Every variable occurrence already
    holds its final index, including those under unary constructors. -/
def draw : Row (Letter rank) (Fin n) → Pair rank (width n)
  | .split b =>
    ([⟨value (.marker b),Pattern.lift s.base⟩,
      ⟨value (.marker (!b)),Pattern.lift s.tip⟩],[])
  | .grow x b => ([⟨value (.marker b),step s.g (value (.aux x b))⟩],[])
  | .pin x b =>
    ([⟨value (.word x b),value (.aux x b)⟩],[⟨value (.marker b),Pattern.lift s.base⟩])
  | .sync x =>
    ([⟨value (.marker false),value (.marker true)⟩],
      [⟨value (.word x false),value (.word x true)⟩])
  | .test (.unit x) => ([],[⟨value (.word x false),value (.marker false)⟩])
  | .test (.letter a x y) => ([],[⟨step a (value (.word x false)),value (.word y false)⟩])
  | .test (.product x y z) =>
    ([⟨value (.marker false),value (.word y true)⟩],
      [⟨value (.word x false),value (.word z true)⟩])
  | .test (.copy x y) => ([],[⟨value (.word x false),value (.word y false)⟩])

theorem draw_eq (r : Row (Letter rank) (Fin n)) :
    draw s r = ((r.premise s).map (Eqn.map value),(r.result s).map (Eqn.map value)) := by
  cases r with
  | test g => cases g <;> rfl
  | _ => simp [draw,Row.premise,Row.result,Eqn.map,step,Pattern.sub,value]

theorem small (r : Row (Letter rank) (Fin n)) :
    (draw s r).1.length + (draw s r).2.length ≤ 2 ∧
      Colouring.written (draw s r).1 + Colouring.written (draw s r).2 ≤ 5 := by
  cases r with
  | test g => cases g <;> simp [draw,Colouring.written,Colouring.size,step_size,value]
  | _ => simp [draw,Colouring.written,Colouring.size,step_size,value,base_size,tip_size]

end JCA.LowerRun
