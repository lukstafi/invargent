import InvarGenT.Native.Arrays
import InvarGenT.Controls

namespace InvarGenT.Native.Dotprod
open Arrays Runtime Formula Controls

/-- The access loop of liquid_dotprod. It reads both arrays at the
    current index, then increments the index. The unindexed accumulator
    is omitted. An inclusive guard spells the complement of n ≤ i. -/
def read (x : Name) := Expr.app (.app (.var 4) (.var x)) (.var 0)
def next := Expr.app (.var 5) (.add (.var 0) (.lit 1))
def second := Expr.letIn .wild (read 3) next
def step := Expr.letIn .wild (read 2) second

def pat : Fin 2 → Pat := fun _ => .bind 0
def count : Fin 2 → Nat := fun _ => 1
def left : (i : Fin 2) → Fin (count i) → Expr :=
  fun i _ => if i = 0 then .var 6 else .var 0
def right : (i : Fin 2) → Fin (count i) → Expr :=
  fun i _ => if i = 0 then .var 0 else .add (.var 6) (.lit (-1))
def body : Fin 2 → Expr := fun i => if i = 0 then .lit 0 else step
def loop := Expr.abs pat count left right body

def progress (n : Nat) : Scheme := fun t =>
  ∃ i : Int, 0 ≤ i ∧ i ≤ n ∧ t = .arr (.int i) (.int 0)

def first := Expr.app (.var 5) (.lit 0)
def size := Expr.app (.var 1) (.var 2)
def program (σ : Scheme) := Expr.letIn (.bind 6) size (.letRec 5 σ loop first)
def run (n : Nat) := program (progress n)

def length : Scheme := fun t => ∃ a n, t = .arr (array a n) (.int n)
def getter : Scheme := fun t =>
  ∃ a n i, InBounds n i ∧ t = .arr (array a n) (.arr (.int i) a)

def base (A : Ty) (n m : Nat) : Env
  | 1 => length
  | 2 => fun t => t = array A n
  | 3 => fun t => t = array A m
  | 4 => getter
  | _ => fun _ => False

def localEnv (A : Ty) (n m : Nat) (σ : Scheme) :=
  ((base A n m).extend [(6,.int n)]).push 5 σ

def under (A : Ty) (n m : Nat) (σ : Scheme) (i : Int) :=
  (localEnv A n m σ).extend [(0,.int i)]

def scope (A : Ty) (n m : Nat) := localEnv A n m (progress n)
def ctx (A : Ty) (n m : Nat) := under A n m (progress n)

variable {w n m : Nat} {i : Int} {A : Ty} {s : Config} {Γ : Env} {c : Bool}

private theorem skip {a e u t} (h : Typed plain false Γ a u) (k : Typed plain c Γ e t) :
    Typed plain c Γ (.letIn .wild a e) t := by
  refine .letIn h (.arm (.inr (.wild _)) ?_)
  intro Δ b _
  cases b
  exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun _ => k)

private theorem read_typed {x k : Nat} (slot : ctx A n m i x (array A k))
    (ok : InBounds k i) : Typed plain false (ctx A n m i) (s.shadow (read x)) A :=
  .app (s := .int i)
    (.app (s := array A k) (.var ⟨A,k,i,ok,rfl⟩) (.var slot)) (.var rfl)

theorem step_typed (order : n ≤ m) (rep : Fits s.w n) (lo : 0 ≤ i) (go : i ≤ (n:Int)-1) :
    Typed plain c (ctx A n m i) (s.shadow step) (.int 0) := by
  have ok : Fits s.w (i+1) := by unfold Fits at *; omega
  exact skip (read_typed (x := 2) (k := n) rfl ⟨lo,by omega⟩)
    (skip (read_typed (x := 3) (k := m) rfl ⟨lo,by omega⟩)
      (.app (s := .int (i+1)) (.var ⟨i+1,by omega,by omega,rfl⟩)
        (Config.add_iff.mpr ⟨i,1,rfl,fun _ => ok,.var rfl,.lit 1⟩)))

theorem loop_typed (order : n ≤ m) (rep : Fits s.w n) (lo : 0 ≤ i) :
    Typed plain true (scope A n m) (s.shadow loop) (.arr (.int i) (.int 0)) := by
  apply Judgment.abs
  intro j
  refine .arm (.inr (.bind 0 _)) ?_
  intro Δ bind _
  cases bind
  have cases : j = 0 ∨ j = 1 := by omega
  rcases cases with rfl | rfl
  · exact .guards (fun _ => n) (fun _ => i) (fun _ => .var rfl)
      (fun _ => .var rfl) (fun _ => .lit 0)
  · have fit : Fits s.w ((n:Int)+(-1)) := by
      have p : (0:Int) < 2^s.w := Int.pow_pos (by decide)
      unfold Fits at *
      omega
    exact .guards (fun _ => i) (fun _ => (n:Int)-1) (fun _ => .var rfl)
      (fun _ => Config.add_iff.mpr ⟨n,-1,rfl,fun _ => fit,.var rfl,.lit (-1)⟩)
      (fun h => step_typed order rep lo (h ⟨0,by decide⟩))

theorem typed (A : Ty) (order : n ≤ m) (rep : Fits s.w n) :
    Typed plain c (base A n m) (s.shadow (run n)) (.int 0) := by
  refine .letIn (s := .int n) (.app (s := array A n) (.var ⟨A,n,rfl⟩) (.var rfl))
    (.arm (.inr (.bind _ _)) ?_)
  intro Δ b _
  cases b
  refine .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
  intro _
  have zero : progress n (.arr (.int 0) (.int 0)) := ⟨0,by omega,by omega,rfl⟩
  refine .letRec trivial ?_ ⟨_,zero⟩ (.app (s := .int 0) (.var zero) (.lit 0))
  rintro _ ⟨k,lo,_,rfl⟩
  exact loop_typed order rep lo

end InvarGenT.Native.Dotprod

namespace InvarGenT.Native.Dotprod
open Arrays Runtime Formula Controls

variable {n m : Nat} {A t : Ty} {i : Int} {σ : Scheme} {s : Config} {c : Bool}

private theorem skip_inv {a b : Expr}
    (typed : Typed plain c (under A n m σ i) (.letIn .wild a b) t) :
    (∃ u, Typed plain false (under A n m σ i) a u) ∧
    Typed plain c (under A n m σ i) b t := by
  cases typed with
  | letIn val arm =>
    cases arm with
    | arm _ body =>
      cases body _ (.wild _) (by intro h; cases h) with
      | guards _ _ _ _ go => exact ⟨⟨_,val⟩,go (fun j => Fin.elim0 j)⟩

private theorem right_access (typed : Typed plain false (under A n m σ i) (s.shadow (read 3)) t) :
    InBounds m i := by
  cases typed with
  | app getter value =>
    cases value with
    | var inst =>
      change _ = Ty.int i at inst
      cases inst
      cases getter with
      | app primitive arr =>
        cases arr with
        | var inst =>
          change _ = array A m at inst
          cases inst
          cases primitive with
          | var inst =>
            obtain ⟨a,n,k,h,eq⟩ := inst
            simp only [array,Ty.arr.injEq,Ty.data.injEq,List.cons.injEq,Ty.int.injEq] at eq
            rcases eq with ⟨⟨_,_,hn,_⟩,hk,_⟩
            subst k
            subst n
            exact h

private theorem resume (typed : Typed plain c (under A n m σ i) (s.shadow next) t) :
    σ (.arr (.int (i+1)) t) := by
  cases typed with
  | app fn arg =>
    obtain ⟨x,y,rfl,_,l,r⟩ := Config.add_iff.mp arg
    cases l with
    | var inst =>
      change Ty.int x = .int i at inst
      cases inst
      cases r
      cases fn with
      | var yes => exact yes

private theorem must_step (typed : Typed plain true (localEnv A n m σ)
    (s.shadow loop) (.arr (.int i) t)) (go : i < n) :
    InBounds m i ∧ σ (.arr (.int (i+1)) t) := by
  cases typed with
  | abs arms =>
    cases arms 1 with
    | arm _ enter =>
      cases enter _ (.bind 0 _) (fun _ => ⟨trivial,fun _ _ => trivial⟩) with
      | guards a b l r pass =>
        have le (j) : a j ≤ b j := by
          cases l j with
          | var inst =>
            change Ty.int (a j) = .int i at inst
            obtain ⟨x,y,eq,_,hx,hy⟩ := Config.add_iff.mp (r j)
            cases hx with
            | var size =>
              change Ty.int x = .int n at size
              cases hy
              rw [Ty.int.inj inst,Ty.int.inj eq,Ty.int.inj size]
              omega
        have body := pass le
        change Typed plain true (under A n m σ i) (s.shadow step) t at body
        have second := (skip_inv body).2
        obtain ⟨⟨_,access⟩,tail⟩ := skip_inv second
        exact ⟨right_access access,resume tail⟩

/-- Every possible recursive annotation must include all the actual
    loop indices. Each live step incurs the right-hand access too. -/
theorem necessary
    (typed : Typed plain c (base A n m) (s.shadow (program σ)) t) : n ≤ m := by
  cases typed with
  | letIn size arm =>
    cases size with
    | app len arr =>
      cases arr with
      | var exactType =>
        change _ = array A n at exactType
        cases exactType
        cases len with
        | var inst =>
          obtain ⟨a,k,eq⟩ := inst
          cases eq
          cases arm with
          | arm _ go =>
            cases go _ (.bind 6 _) (by intro h; cases h) with
            | guards _ _ _ _ enter =>
              cases enter (fun j => Fin.elim0 j) with
              | letRec _ instances _ init =>
                have zero : σ (.arr (.int 0) t) := by
                  cases init with
                  | app f arg =>
                    cases arg
                    cases f with
                    | var inst => exact inst
                have all (j : Nat) (le : j ≤ n) : σ (.arr (.int j) t) := by
                  induction j with
                  | zero => exact zero
                  | succ j ih =>
                    have prev := instances _ (ih (by omega))
                    exact (must_step prev (by omega)).2
                apply Nat.le_of_not_gt
                intro bad
                have out := (must_step (instances _ (all m (by omega))) (by omega)).1
                unfold InBounds at out
                omega

end InvarGenT.Native.Dotprod

namespace InvarGenT.Native.Dotprod
open Controls Formula
variable {n m : Nat} {A : Ty} {s : Config}

/-- The weaker of the two length relations in the overview is exact,
    even when the solution can choose the whole recursive scheme and
    the final type. -/
theorem inference_iff (rep : Fits s.w n) :
    (∃ σ t, Accepted Valid (gen plain true (base A n m) (s.shadow (program σ)) t)) ↔
      n ≤ m := by
  simp only [ideal_iff,gen_iff]
  exact ⟨fun ⟨_,_,h⟩ => necessary h,fun le => ⟨progress n,_,typed _ le rep⟩⟩

theorem no_solution {check : Prop → Formula → Prop} (trust : Reliable check)
    (short : m < n) (σ : Scheme) (t : Ty) :
    ¬ Accepted check (gen plain true (base A n m) (s.shadow (program σ)) t) :=
  fun passed => (Nat.not_le_of_gt short)
    (necessary ((gen_iff ..).mp (accepted_holds trust passed)))

end InvarGenT.Native.Dotprod
