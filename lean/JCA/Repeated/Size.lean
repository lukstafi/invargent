import JCA.Repeated.Halting
import JCA.Colouring.Size

/- Count constructor and variable occurrences in the written conclusion.
   A padded binary fork contributes exactly the arity of the target
   branching symbol, in addition to the initial leaf. -/
namespace JCA.Repeated.Size
open Binary Binary.Signature Branching Pattern Colouring BinaryJCA.OneConstant

variable {S X Y : Type} {r : S → Nat}

def forks : Bin X → Nat
  | .fork x y => forks x + forks y + 1
  | _ => 0

def kit (P : Padding r) : Kit r := ⟨P.a,P.zero,P.f,P.branch⟩

variable (P : Padding r)

theorem null_eq : (P.null : Pattern r X) = lift (kit P).atom := by
  rw [Padding.null,Kit.atom,lift]
  congr 1; funext i; exact (P.zeroElim i).elim

def write (σ : X → Y) (t : Bin X) := (P.pad.term (embed t)).sub (fun i => hole (σ i))

theorem write_leaf (σ : X → Y) : write P σ .a = lift (kit P).atom := by
  rw [write,embed,Frames.term,Padding.pad]
  simp only [null_eq,sub_lift]

theorem write_fork (σ : X → Y) (x y : Bin X) :
    write P σ (.fork x y) = (kit P).pair (write P σ x) (write P σ y) := by
  rw [write,embed,Frames.term,Padding.pad]
  simp only [Padding.pair,sub_sub,sub,Kit.pair]
  congr 1
  funext i
  split
  · rfl
  · split
    · rfl
    · simp only [null_eq,sub_lift]

theorem exact_size (σ : X → Y) (t : Bin X) :
    size (write P σ t) = forks t * r P.f + 1 := by
  induction t with
  | a => simp [write_leaf,forks]
  | b =>
    change size (write P σ .a) = _
    simp [write_leaf,forks]
  | hole => simp [write,embed,Frames.term,sub,size,forks]
  | fork x y ih jh =>
    have eq := (kit P).pair_size (write P σ x) (write P σ y)
    rw [ih,jh] at eq
    rw [write_fork,forks,Nat.succ_mul,Nat.add_mul]
    change _ + 1 = _ + _ + r P.f at eq
    omega

theorem wrap_cost (i n : Nat) (t : Bin X) :
    forks (wrap i n t) = forks (wrap i n (.a : Bin X)) + forks t := by
  induction n generalizing i with
  | zero => simp [wrap,forks]
  | succ n ih =>
    rw [wrap,wrap]
    simp only [makeMacro,pack,forks]
    have h := ih (i+1)
    omega

variable {A : Type} (L : Layout A) (g : A)

def pairCost (X : Type) := forks (suffix L 0 g [.a,.a] : Bin X)

theorem suffix_cost (x y : Bin X) :
    forks (suffix L 0 g [x,y]) = pairCost L g X + forks x + forks y := by
  rw [suffix,wrap_cost,pairCost,suffix,wrap_cost _ _ (makeMacro _ [.a,.a])]
  simp only [makeMacro,pack,forks]
  omega

theorem positive (X : Type) : 0 < pairCost L g X := by
  rw [pairCost,suffix,wrap_cost,makeMacro,forks]
  omega

end JCA.Repeated.Size
