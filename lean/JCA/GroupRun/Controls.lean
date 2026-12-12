import JCA.GroupRun.Unfold
import JCA.GroupRun.Counts

namespace JCA.GroupRun.Controls
open Words (Letter Signature Solvable System)

def rank : Option Bool → Nat
  | none => 0
  | some _ => 1

def g : Letter rank := ⟨some false,rfl⟩
def b : Letter rank := ⟨some true,rfl⟩
def sig : Signature rank := ⟨none,rfl,g⟩
def alphabet := [none,some false,some true]
theorem mono (x) : rank x ≤ 1 := by cases x <;> simp [rank]

def literal (a : Letter rank) : System (Letter rank) (Fin 0) := [([.inl g],[.inl a])]

def one (a : Letter rank) := run sig b (literal a)

theorem letter_iff (a : Letter rank) : (one a).result.Yes ↔ a = g := by
  rw [one,(measured sig b mono (by decide) alphabet _).1]
  exact ⟨fun ⟨σ,h⟩ => (List.cons.inj (h _ (.head _))).1.symm,
    fun eq => ⟨Fin.elim0,by simp [Words.Satisfies,literal,eq]⟩⟩

example : (one g).result.Yes := (letter_iff g).mpr rfl
example : ¬(one b).result.Yes := mt (letter_iff b).mp (by decide)

/-- A product gate on a shared word variable. Without the extra
    leading letter every word works. With it no finite word works. -/
def cycle (extra : Bool) : System (Letter rank) (Fin 1) :=
  [(if extra then [.inl g,.inr 0] else [.inr 0],[.inr 0])]

theorem cycle_iff (extra) : (run sig b (cycle extra)).result.Yes ↔ extra = false := by
  rw [(measured sig b mono (by decide) alphabet _).1]
  cases extra with
  | false => exact ⟨fun _ => rfl,fun _ => ⟨fun _ => [],by simp [Words.Satisfies,cycle]⟩⟩
  | true =>
    refine ⟨?_,fun h => by contradiction⟩
    rintro ⟨σ,h⟩
    have len := congrArg List.length (h _ (.head _))
    simp [cycle] at len

def empty := run sig b ([] : System _ (Fin 0))

def inspect {n : Nat} (e : Eqn rank (Fin n)) : Nat × List (Option Bool) :=
  let index := match e.lhs with
    | .hole i => i.val
    | .node .. => n
  (index,(Monadic.flatten mono e.rhs).word.map Subtype.val)

def ports := empty.result.sample.map inspect

example : ports = [(5,[g.val,g.val,b.val,b.val]),(3,[g.val,b.val,b.val]),(1,[g.val])] := by decide
example : empty.ticks = 715 := by decide
example : empty.result.size alphabet = 76 := by decide

set_option maxRecDepth 4096 in
example : (one b).ticks = 173969 := by decide +kernel

example : count (one g).result.n = 3157 := by decide

def report {m : Nat} (es : System (Letter rank) (Fin m)) :=
  let r := run sig b es
  (r.result.n,count r.result.n,r.ticks,r.result.size alphabet)

def compareRuns {m : Nat} (es : System (Letter rank) (Fin m)) :=
  let p := run sig b es
  let d := Flat.run mono sig b es
  (p.result.n,count p.result.n,p.result.equations,p.ticks,d.ticks,d.result.size alphabet)

example : compareRuns ([] : System _ (Fin 0)) = (1,7,15,715,1174,76) := by decide

end JCA.GroupRun.Controls
