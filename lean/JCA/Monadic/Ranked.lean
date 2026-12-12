import JCA.Monadic.Combine
import JCA.Words.Chain
import JCA.Presentation

namespace JCA.Monadic
open Words

variable {S H : Type} {rank : S → Nat}

abbrev Mono (rank : S → Nat) := ∀ s, rank s ≤ 1
abbrev Const (rank : S → Nat) := {s : S // rank s = 0}
abbrev Value (rank : S → Nat) := Ground (Letter rank) (Const rank)
abbrev Flat (rank : S → Nat) (H : Type) := Term (Letter rank) (Const rank) H

def nullary {α : Sort u} (z : Const rank) (i : Fin (rank z.val)) : α :=
  False.elim (by have := i.isLt; have := z.property; omega)

def ground (v : Value rank) : Tree rank :=
  applyWord v.1 (.node v.2.val (nullary v.2))

theorem ground_add (w : List (Letter rank)) (v : Value rank) :
    ground (add w v) = applyWord w (ground v) := apply_append ..

theorem injective {u v : Value rank} : ground u = ground v ↔ u = v := by
  constructor
  · obtain ⟨u,x⟩ := u
    obtain ⟨v,y⟩ := v
    induction u generalizing v with
    | nil =>
      cases v with
      | nil =>
        intro eq
        have diff : x = y := Subtype.ext (Tree.node.inj eq).1
        rw [diff]
      | cons b v =>
        intro eq
        have e : x.val = b.val := (Tree.node.inj eq).1
        have := x.property
        rw [e,b.property] at this
        contradiction
    | cons a u ih =>
      cases v with
      | nil =>
        intro eq
        have e : a.val = y.val := (Tree.node.inj eq).1
        have := a.property
        rw [e,y.property] at this
        contradiction
      | cons b v =>
        intro eq
        obtain ⟨rfl,same⟩ := next_inj (a := a) (b := b) eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ih v same)
        rfl
  · exact congrArg ground

variable (mono : Mono rank)

def flatten : Pattern rank H → Flat rank H
  | .hole x => ⟨[],.inr x⟩
  | .node f args =>
    if h : rank f = 0 then ⟨[],.inl ⟨f,h⟩⟩ else
      let first : Fin (rank f) := ⟨0,by omega⟩
      let t := flatten (args first)
      ⟨⟨f,by have := mono f; omega⟩ :: t.word,t.leaf⟩

def rebuild (p : Flat rank H) : Pattern rank H :=
  spell p.word (match p.leaf with
    | .inl z => .node z.val (nullary z)
    | .inr x => .hole x)

theorem tree_roundtrip (p : Pattern rank H) : rebuild (flatten mono p) = p := by
  induction p with
  | hole => rfl
  | node f args ih =>
    rw [flatten]
    split
    · rename_i z
      unfold rebuild
      simp only [spell]
      congr 1
      funext j
      exact False.elim (by have : j.val < rank f := j.isLt; omega)
    · rename_i h
      let i : Fin (rank f) := ⟨0,by omega⟩
      change Pattern.node f (fun _ => rebuild (flatten mono (args i))) = _
      rw [ih i]
      congr 1
      funext j
      have only (q : Fin (rank f)) : q = i := by have := mono f; omega
      exact congrArg args (only j).symm

theorem eval_rebuild (p : Flat rank H) (θ : H → Value rank) :
    (rebuild p).eval (ground ∘ θ) = ground (p.value θ) := by
  unfold rebuild Term.value
  rw [eval_spell,ground_add]
  cases p.leaf with
  | inr x => rfl
  | inl z =>
    congr 1
    change Tree.node z.val _ = Tree.node z.val _
    congr 1
    funext i
    exact nullary z i

include mono in
theorem onto (t : Tree rank) : ∃ v : Value rank, ground v = t := by
  induction t with
  | node f args ih =>
    by_cases h : rank f = 0
    · refine ⟨([],⟨f,h⟩),?_⟩
      change Tree.node f _ = _
      congr 1
      funext j
      exact False.elim (by have : j.val < rank f := j.isLt; omega)
    · let i : Fin (rank f) := ⟨0,by omega⟩
      obtain ⟨v,eq⟩ := ih i
      refine ⟨add [⟨f,by have := mono f; omega⟩] v,?_⟩
      rw [ground_add,eq,applyWord,applyWord,next]
      congr 1
      funext j
      have only (q : Fin (rank f)) : q = i := by have := mono f; omega
      exact congrArg args (only j).symm

end JCA.Monadic
