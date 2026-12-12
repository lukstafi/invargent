import JCA.Direct.Choices
import JCA.Front.Stream

namespace JCA.Front
open DAG Monadic Direct
variable {C I B : Type} {l n k : Nat}

def visits (l k : Nat) := (l+1) + scanCost l k

@[inline] def byName (hn : n ≤ l) (f : Fin n → List B)
    (w : ∀ i, Stream (f i) k) :
    Stream ((names n).flatMap f) (visits l k) :=
  Stream.use ((enumerate (fun i : Fin n => i)).weaken (Nat.succ_le_succ hn))
    (fun xs => xs.flatMap f) (fun xs eq =>
      Stream.loop _ xs (by rw [eq,List.length_ofFn]; exact hn) fun x _ => w x)

def selectCost (l : Nat) := scanCost l (scanCost l 2) + (scanCost l 1 + 1)

def chooseCost (l : Nat) := visits l (selectCost l) + 1

def orderCost (l : Nat) := visits l (scanCost l (visits l 2 + 1))

variable [DecidableEq C] (ts : List (Tip C n)) (ht : ts.length ≤ l)
    (hn : n ≤ l) (U : Fin n → Prop) [DecidablePred U]

@[inline] def selectRun (x : Fin n) :
    Stream (uniqueAt (I := I) ts x) (selectCost l) :=
  Stream.append
    (Stream.use ((Stream.finish (Stream.map (fun t => (Wire.tip (I := I) x t,true)) ts)).weaken
      (scan_mono ht (Nat.le_refl _))) (fun c => [c]) (fun c _ => Stream.one c))
    (Stream.loop _ ts ht fun t _ => Stream.loop _ ts ht fun u _ =>
      if h : t = u then fun tail => ⟨tail,2,by simp [h],Nat.le_refl _⟩ else
        fun tail => ⟨[(.tip x t,false),(.tip x u,false)]::tail,2,by simp [h],Nat.le_refl _⟩)

@[inline] def choicesRun : Stream (choices (I := I) ts) (chooseCost l) :=
  Stream.append (Stream.one _) (byName hn _ (selectRun ts ht))

@[inline] def orderAtRun (x : Fin n) (t : Tip C n) :
    Stream (orderAt (I := I) U x t) (visits l 2 + 1) := by
  unfold orderAt
  split
  · cases t with
    | inl z => exact Stream.weaken (Stream.one _) (Nat.le_add_left ..)
    | inr a =>
      exact Stream.visit (byName hn _ fun y =>
        if h : y < x then
          fun tail => ⟨[(.tip x (.inr a),false),(.tip y (.inr a),false)]::tail,2,
            by simp [h],Nat.le_refl _⟩
        else fun tail => ⟨tail,2,by simp [h],Nat.le_refl _⟩)
  · exact Stream.weaken Stream.nil (Nat.le_add_left ..)

@[inline] def orderRun : Stream (order (I := I) ts U) (orderCost l) :=
  byName hn _ fun x => Stream.loop _ ts ht fun t _ => orderAtRun hn U x t

end JCA.Front
