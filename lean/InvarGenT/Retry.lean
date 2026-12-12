import InvarGenT.Loading
import InvarGenT.Controls

/- A Packet n contains an integer m with n = m and m ≥ 0. A primitive
   accepts only nonnegative packets. The wrapper has an unrestricted
   packet argument and so needs the invariant retry. -/
namespace InvarGenT.Runtime.Retry
open Pat.Examples Formula Controls

def packet (n : Int) := Ty.data 0 [] [n]

def nonnegative (t : Ty) : Prop := ∀ n, t = packet n → 0 ≤ n

def facts : Nat → Invariant
  | 0 => plain
  | _+1 => nonnegative

def signature (k : Ctor) := k = pack

theorem rounds : Rounds (Rule signature) facts where
  initial _ := trivial
  step r t fields rule _ := by
    change nonnegative t
    cases rule with
    | integer | boolean | arrow => intro n eq; contradiction
    | @block k a b declared guard =>
      change k = pack at declared
      subst k
      simp [nonnegative, packet, pack] at *
      omega

def consumes : Scheme :=
  fun t => ∃ n, 0 ≤ n ∧ t = .arr (packet n) .bool

def wrapper : Scheme :=
  fun t => ∃ n, t = .arr (packet n) .bool

def forward := Expr.app (.var 10) (.var 0)
def fn := single (.bind 0) 0 Fin.elim0 Fin.elim0 forward
def test := Expr.app (.var 1) (.ctor pack (fun _ => .lit 2))
def item := Item.recursive 1 wrapper fn [test]
def program := [Item.prim 10 consumes, item]
def base := empty.push 10 consumes

theorem required : ¬ (item.goal plain base).Holds := by
  rw [Item.goal_iff]
  intro h
  cases h with
  | recursive _ _ body _ =>
    have bad := body (.arr (packet (-1)) .bool) ⟨-1, rfl⟩
    cases bad with
    | abs arms =>
      cases arms 0 with
      | arm _ go =>
        cases go _ (.bind 0 _) (fun _ => ⟨trivial, fun _ _ => trivial⟩) with
        | guards _ _ _ _ rest =>
          have call := rest fun j => Fin.elim0 j
          cases call with
          | app f x =>
            cases f with
            | var inst =>
              cases x with
              | var arg =>
                simp [Env.extend, Env.push, base, consumes, packet] at inst arg
                obtain ⟨_, hn, eq⟩ := inst
                rw [arg] at eq
                simp at eq
                omega

theorem checked : Checked Valid (facts 1) empty program := by
  refine ⟨Or.inl ((ideal_iff _).mpr trivial), Or.inr ((ideal_iff _).mpr ?_), trivial⟩
  change (item.goal nonnegative base).Holds
  apply (Item.goal_iff ..).mpr
  refine .recursive trivial ⟨_, 0, rfl⟩ ?_ ?_
  · rintro t ⟨n,rfl⟩
    apply Judgment.abs
    intro i
    refine .arm (.inr (.bind _ _)) ?_
    intro Δ bind info
    cases bind
    have nn := (info rfl).1 n rfl
    exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      fun _ => .app (s := packet n) (.var ⟨n, nn, rfl⟩) (.var rfl)
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact .app (s := packet 2) (.var ⟨2, rfl⟩)
      (.ctor (k := pack) (2 : Int) (2 : Int) ⟨rfl, by decide⟩ (fun _ => .lit 2))

end InvarGenT.Runtime.Retry

namespace InvarGenT.Runtime.Retry
open Pat.Examples Formula Controls

inductive Addr where | external | code | two | box | answer

def start : Store Addr := fun _ => .external
def foreign : Name → Addr := fun _ => .external
def saved := (start.push 10 .external).push 1 .code
def inside := saved.extend [(0, Addr.box)]

def heap : Heap Addr
  | .external => .primitive 10
  | .code => .closure saved fn
  | .two => .integer 2
  | .box => .block pack (fun _ => .two)
  | .answer => .boolean true

def ext : External := fun x a b => x = 10 ∧ consumes (.arr a b)
def calls : Calls Addr := fun x _ v => x = 10 ∧ v = .answer

theorem contract : Contract (facts 1) ext heap calls := by
  rintro x u v a b ⟨_, n, _, eq⟩ _ ⟨_, rfl⟩
  cases eq
  exact Has.close (.boolean true)

theorem supplied : ∀ i ∈ program, Supplies (facts 1) ext heap foreign i := by
  intro i mem
  simp [program] at mem
  rcases mem with rfl | rfl
  · rintro t ⟨n, nn, rfl⟩
    exact Has.close (.primitive ⟨rfl, n, nn, rfl⟩)
  · trivial

theorem coverage : Covered heap signature := by
  intro v k fields eq
  cases v <;> cases eq
  rfl

theorem focus : Focus heap calls foreign start program saved test :=
  .later .prim (.test (.closure rfl) (by simp))

theorem argument :
    Eval heap calls saved (.ctor pack (fun _ => .lit 2)) .box :=
  .block (ws := fun _ => .two) (fun _ => .lit rfl) rfl

theorem path : Reaches heap calls saved test inside forward :=
  .next .here (.arm (n := 1) (p := fun _ => .bind 0) (m := fun _ => 0)
    (l := fun _ => Fin.elim0) (r := fun _ => Fin.elim0) (e := fun _ => forward)
    (saved := saved) 0 (.var 1) argument rfl (.bind _ _)
    (Or.inr ⟨rfl, fun j => Fin.elim0 j⟩))

theorem safe_call : ¬ Failure ext (facts 1) heap calls inside forward :=
  checked_safety valid_reliable coverage rounds contract supplied
    (fun _ _ h => h.elim) checked focus path

theorem returns : Eval heap calls saved test .answer :=
  .apply (n := 1) (p := fun _ => .bind 0) (m := fun _ => 0)
    (l := fun _ => Fin.elim0) (r := fun _ => Fin.elim0) (e := fun _ => forward)
    (saved := saved) (u := Fin.elim0) (w := Fin.elim0) (s := Fin.elim0) (t := Fin.elim0)
    0 (.var 1) argument rfl (.bind _ _) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (.call (x := 10) (.var 10) (.var 0) rfl ⟨rfl, rfl⟩)

end InvarGenT.Runtime.Retry
