import JCA.Repeated.Parameter
import JCA.Repeated.Measure

namespace JCA.Repeated
namespace Interpreter
open CM2

def op : Symbol → Nat → Op
  | .il,_ => .incL
  | .ir,_ => .incR
  | .dl,n => .decL n
  | .dr,n => .decR n
  | _,_ => .incL

def parse (s : Symbol) (n : Nat) : Tape → Code
  | [] => []
  | .tick :: t => parse s (n+1) t
  | .sep :: t => op s n :: parse .sep 0 t
  | a :: t => parse a 0 t

theorem parse_address (s : Symbol) (n k : Nat) (t : Tape) :
    parse s n (ticks k ++ .sep :: t) = op s (n+k) :: parse .sep 0 t := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [ticks,List.cons_append,parse,ih,show n+1+k=n+(k+1) by omega]

theorem parse_tape (M : Code) : parse .sep 0 (tape M) = M := by
  induction M with
  | nil => rfl
  | cons i tail ih =>
    have step : parse .sep 0 (word i ++ tape tail) =
        parse (glyph i) 0 (ticks (dest i) ++ .sep :: tape tail) := by
      cases i <;> simp [word,glyph,parse]
    change parse .sep 0 (word i ++ tape tail) = _
    rw [step,parse_address,Nat.zero_add,ih]
    cases i <;> rfl

end Interpreter

namespace Universal
open Interpreter Stacks History Rigid

theorem input_inj (x y : Instance) (eq : start x = start y) : x = y := by
  have h := visible_inj eq
  rcases x with ⟨M,p,m,n⟩
  rcases y with ⟨N,q,j,k⟩
  simp only [input,node,Frame.mk.injEq,Five.mk.injEq,true_and] at h
  obtain ⟨code,l,r,i⟩ := h
  have same : M = N := by rw [← parse_tape M,code,parse_tape]
  have num {a b} (h : ticks a = ticks b) : a = b := by
    rw [← ticks_length a,h,ticks_length]
  rw [same,num l,num r,num i]

variable {A U : Type}

def tree (x : Instance) : Chains.Data (Sym A View U) := data Sym.seen (start x)

theorem tree_inj {x y : Instance} (h : tree (A := A) (U := U) x = tree y) : x = y :=
  input_inj x y (data_inj (fun _ _ e => Sym.seen.inj e) h)

theorem tape_size (t : Tape) :
    size (data (C := Sym A View U) Sym.seen (Stacks.tape t)) = 1 + 2 * t.length := by
  have w (l : Tape) : size (data (C := Sym A View U) Sym.seen (Stacks.pack l (.atom .last))) =
      1 + 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change 1 + size (data (C := Sym A View U) Sym.seen (Stacks.pack l (.atom .last))) + 1 = _
      rw [ih,List.length_cons]
      omega
  rw [Stacks.tape,w,List.length_reverse]

theorem tree_size (x : Instance) : size (tree (A := A) (U := U) x) = 11 + 2 * length x := by
  simp only [tree,start,visible,input,node,data,size,tape_size,List.length_nil,length,
    symbolsOf,List.length_append]
  omega

end Universal
end JCA.Repeated
