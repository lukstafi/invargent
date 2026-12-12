import JCA.LocalSlots.Solve

namespace JCA.LocalSlots.Packet
open Programs Pattern Branching

variable {S T X H B : Type} {r : S → Nat} {k : T → Nat}

def base : Tree (wire r) := .node (.inr false) Fin.elim0

def alphabet (r : S → Nat) : Alphabet (wire r) :=
  ⟨base,.inr false,.inr true,by intro h; cases h⟩

def includeOld (r : S → Nat) : Frames r (wire r) where
  frame s := node (.inl s) hole

def before (i : Bool) (x : Entry r) : Pattern (wire r) Nat :=
  (includeOld r).term (if i then x.1.2.1 else x.1.1.1)

def after (i : Bool) (x : Entry r) : Pattern (wire r) Nat :=
  (includeOld r).term (if i then x.1.2.2 else x.1.1.2)

def Pass (xs : Packet r) (i : Bool) :=
  (∃ θ, ∀ x ∈ xs, Matches (before i x) (x.2.eval θ)) ∧
    ∀ θ, (∀ x ∈ xs, Matches (before i x) (x.2.eval θ)) →
      ∀ x ∈ xs, Matches (after i x) (x.2.eval θ)

def Valid (xs : Packet r) := ∀ i, Pass xs i

def Interprets (F : Frames (wire r) k) (xs : Packet r) := ∀ i,
  (∃ θ, ∀ x ∈ xs, Matches (F.term (before i x)) ((F.term x.2).eval θ)) ∧
    ∀ θ, (∀ x ∈ xs, Matches (F.term (before i x)) ((F.term x.2).eval θ)) →
      ∀ x ∈ xs, Matches (F.term (after i x)) ((F.term x.2).eval θ)

variable (P : Program r X)

/-- A left inverse of loading a wire term. Only the old symbols, the
    arrow and R appear in the image, so T and E can be erased here. -/
def forget : Frames P.rank (wire r) where
  frame
    | .original s => node (.inl s) hole
    | .result => node (.inr false) hole
    | .arrow => node (.inr true) hole
    | .tag | .field _ => lift base

theorem forget_load (p : Pattern (wire r) H) (θ : H → P.Ty) :
    (forget P).tree (((load P).term p).eval θ) = p.eval (fun z => (forget P).tree (θ z)) := by
  induction p with
  | hole => rfl
  | node s f ih =>
    rcases s with s|(_|_) <;>
      simp only [forget,load,Frames.tree,Frames.term,sub,eval] at * <;>
      exact congrArg _ (funext ih)

theorem back {xs : Packet r} (ok : Interprets (load P) xs) : Valid xs := by
  intro i
  constructor
  · obtain ⟨θ,e⟩ := (ok i).1
    refine ⟨fun z => (forget P).tree (θ z),fun x m => ?_⟩
    obtain ⟨η,h⟩ := e x m
    exact ⟨_,(forget_load _ _ _).symm.trans
      ((congrArg (forget P).tree h).trans (forget_load _ _ _))⟩
  · intro θ e x m
    let μ z := (load P).tree (θ z)
    have pre (y) (my : y ∈ xs) :
        Matches ((load P).term (before i y)) (((load P).term y.2).eval μ) := by
      obtain ⟨η,h⟩ := e y my
      refine ⟨fun z => (load P).tree (η z),?_⟩
      unfold μ
      rw [Frames.eval_term,Frames.eval_term,h]
    obtain ⟨η,k⟩ := (ok i).2 μ pre x m
    have g := congrArg (forget P).tree k
    rw [forget_load,forget_load] at g
    have inv (z) : (forget P).tree (μ z) = θ z := by
      unfold μ
      induction θ z with
      | node s f ih =>
        rcases s with s|(_|_) <;> simp only [load,forget,Frames.tree,eval] at * <;>
          exact congrArg _ (funext ih)
    rw [funext inv] at g
    exact ⟨_,g⟩

theorem old (p : Pattern r H) :
    (load P).term ((includeOld r).term p) = P.extend.term p := by
  induction p with
  | hole => rfl
  | node s f ih =>
    simp only [load,includeOld,Frames.term,Program.extend,sub] at *
    exact congrArg _ (funext ih)

theorem preserves : (load P).Keeps := by
  rintro (s|(_|_)) i <;> exact ⟨i,rfl⟩

end JCA.LocalSlots.Packet
