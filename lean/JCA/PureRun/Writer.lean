import JCA.PureRun.Document

namespace JCA.PureRun.Flat
open GroundPin renaming Alphabet → Kit
open BitPins.Emit.Meter (fill fill_eq)
variable {S : Type} {rank : S → Nat} (A : Kit rank)

/-- Emit the side leaves after the distinguished child, then the child
    itself, then the earlier leaves and root. No append traverses a word. -/
def line : Nat → List S → List S × Nat
  | 0, tail => (A.a::tail,2)
  | n+1, tail =>
    let suffix := fill (fun _ => (A.a,1)) (after A) tail 0
    let child := line n suffix.1
    let front := fill (fun _ => (A.a,1)) (before A) child.1 0
    (A.g::front.1,suffix.2+child.2+front.2+8)

def stepCost (r : Nat) := r*5+5

theorem line_eq (n : Nat) (tail : List S) :
    line A n tail = (preorder (A.spine n) ++ tail,n*stepCost (rank A.g)+2) := by
  induction n generalizing tail with
  | zero =>
    change _ = (preorder A.base ++ tail,_)
    rw [base]
    simp [line]
  | succ n ih =>
    simp only [line,fill_eq (f := fun _ => A.a) (c := 1) (fun _ => rfl),List.map_const',
      List.length_range,Nat.zero_add,ih,step,List.cons_append,List.append_assoc,Nat.succ_mul]
    congr 1
    have := count_sides A
    unfold stepCost
    omega

def lines : List Nat → List (List S) × Nat
  | [] => ([],1)
  | n::ns =>
    let body := line A n []
    let tail := lines ns
    (body.1 :: tail.1,body.2+tail.2+4)

def lineCost (r : Nat) (xs : List Nat) := xs.length*6 + xs.sum*stepCost r + 1

theorem lines_eq (xs : List Nat) :
    lines A xs = (xs.map (preorder ∘ A.spine),lineCost (rank A.g) xs) := by
  induction xs with
  | nil => simp [lines,lineCost]
  | cons n ns ih =>
    rw [lines,line_eq,ih,List.append_nil,List.map_cons,Function.comp_apply]
    simp only [lineCost,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul]
    congr 1
    omega

def writeCost (r : Nat) (p : Packet) := lineCost r p.labels + 4

def write (p : Packet) : Document S × Nat :=
  let words := lines A p.labels
  (⟨p.d,p.c,words.1⟩,words.2+4)

theorem write_eq (p : Packet) : write A p = (encode A p,writeCost (rank A.g) p) := by
  rw [write,lines_eq]
  rfl

def cost (r m B : Nat) (ws : List Nat) :=
  Meter.cost m B ws + writeCost r (compile m B ws) + 1

def run (m B : Nat) (ws : List Nat) :
    DAG.Run (encode A (compile m B ws)) (cost (rank A.g) m B ws) :=
  let a := PureRun.run m B ws
  let b := write A a.result
  ⟨b.1,a.ticks+b.2+1,
    by rw [show b = _ from write_eq _ _,a.correct],
    by
      rw [show b = _ from write_eq _ _,a.correct]
      exact Nat.succ_le_succ (Nat.add_le_add_right a.bound _)⟩

theorem exact_ticks (m B : Nat) (ws : List Nat) :
    (run A m B ws).ticks = cost (rank A.g) m B ws := by
  simp only [run,write_eq,DAG.Work.correct,PureRun.exact_ticks,cost]

end JCA.PureRun.Flat
