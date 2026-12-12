import JCA.Designated.Directed

namespace JCA.Designated.Tracks
open Raw

variable {S B : Type} {rank : S → Nat}
    {R : Bool → Rules rank} {goal : B → Shade → Raw rank B} {c d : Shade}
    {k : Stamp rank B} {x y z : Raw rank B}

theorem different : ∀ p i, ¬ step (p,i) (p,i) := by decide

theorem distinct {c d} (s : step c d) : c ≠ d := by
  rintro rfl
  exact different _ _ s

theorem Edge.info (h : Edge R goal c d k x y) :
    c ≠ d ∧ adj c d ∧ owner x = some c ∧ owner y = some d := by
  cases h with
  | shade ne a | endAt ne a => exact ⟨ne,a,rfl,rfl⟩
  | change s _ => exact ⟨distinct s,step_adj s,owner_paint ..,owner_paint ..⟩
  | last s => exact ⟨distinct s,step_adj s,rfl,rfl⟩

theorem Edge.unique {u v} (h : Edge R goal c d k x y) (other : Edge R goal c d k u v) :
    x = u ∧ y = v := by
  cases h <;> cases other <;> exact ⟨rfl,rfl⟩

theorem Edge.near (h : Edge R goal c d k x y) : Near R goal x y ∧ Near R goal y x := by
  cases h with
  | shade _ a => exact ⟨.shade a,.shade (symm a)⟩
  | endAt _ a => exact ⟨.endAt a,.endAt (symm a)⟩
  | change s r => exact ⟨.change s r,.reverse s r⟩
  | last s => exact ⟨.last s,.more s⟩

theorem Port.info (h : Port R goal c d k x) :
    c ≠ d ∧ adj c d ∧ (owner x = some c ∨ owner x = some d) := by
  obtain ⟨l,r,e,w⟩ := h
  obtain ⟨a,b,s,t⟩ := e.info
  rcases w with rfl|rfl
  · exact ⟨a,b,.inl s⟩
  · exact ⟨a,b,.inr t⟩

theorem Port.same (h : Port R goal c d k x) (g : Port R goal c d k y) : Near R goal x y := by
  obtain ⟨l,r,e,w⟩ := h
  obtain ⟨a,b,f,v⟩ := g
  obtain ⟨rfl,rfl⟩ := e.unique f
  rcases w with rfl|rfl <;> rcases v with rfl|rfl
  · exact .same _
  · exact e.near.1
  · exact e.near.2
  · exact .same _

/-- A port body has an ordinary value and a value at the right call.
    Leaves may select a port or quote a literal. The same outer tree
    is used in both calls. -/
inductive Call (R : Bool → Rules rank) (goal : B → Shade → Raw rank B) :
    Raw rank B → Raw rank B → Prop
  | literal (x) : Call R goal x x
  | select {c d k x} : Port R goal c d k x → Call R goal x (mark c d k)
  | byCtor {g a b} {xs ys : Fin (rank g) → Raw rank B} :
    Call R goal a b → (∀ i, Call R goal (xs i) (ys i)) →
    Call R goal (ctor g a xs) (ctor g b ys)
  | byCell {b u v x y s t} :
    Call R goal u v → Call R goal x y → Call R goal s t →
    Call R goal (cell b u x s) (cell b v y t)

theorem Call.ends (h : Call R goal x y) : Near R goal x y ∧ Near R goal y x := by
  induction h with
  | literal => exact ⟨.same _,.same _⟩
  | select h => exact ⟨.marker h h.info.1 h.info.2.1 h.info.2.2,
      .unmark h h.info.1 h.info.2.1 h.info.2.2⟩
  | byCtor _ _ a b =>
    exact ⟨.byCtor a.1 (fun i => (b i).1),.byCtor a.2 (fun i => (b i).2)⟩
  | byCell _ _ _ a b c =>
    exact ⟨.byCell a.1 b.1 c.1,.byCell a.2 b.2 c.2⟩

theorem join (a : Call R goal x z) (other : Call R goal y z) : Near R goal x y := by
  induction a generalizing y with
  | literal => exact other.ends.2
  | select h =>
    cases other with
    | literal => exact (Call.select h).ends.1
    | select g => exact h.same g
  | byCtor i f a b =>
    cases other with
    | literal => exact (Call.byCtor i f).ends.1
    | byCtor j g => exact .byCtor (a j) (fun k => b k (g k))
  | byCell i j k a b c =>
    cases other with
    | literal => exact (Call.byCell i j k).ends.1
    | byCell f g h => exact .byCell (a f) (b g) (c h)

def Joined (R : Bool → Rules rank) (goal : B → Shade → Raw rank B) (x y : Raw rank B) :=
  ∃ z, Call R goal x z ∧ Call R goal y z

theorem Edge.joined (h : Edge R goal c d k x y) : Joined R goal x y :=
  ⟨_,.select ⟨_,_,h,.inl rfl⟩,.select ⟨_,_,h,.inr rfl⟩⟩

theorem Joined.symm (h : Joined R goal x y) : Joined R goal y x :=
  ⟨_,h.choose_spec.2,h.choose_spec.1⟩

theorem joined_iff : Joined R goal x y ↔ Near R goal x y := by
  refine ⟨fun ⟨_,a,b⟩ => join a b,?_⟩
  intro h
  induction h with
  | same => exact ⟨_,.literal _,.literal _⟩
  | @shade c d a =>
    by_cases e : c = d
    · cases e; exact ⟨_,.literal _,.literal _⟩
    exact (Edge.shade e a).joined
  | @endAt b c d a =>
    by_cases e : c = d
    · cases e; exact ⟨_,.literal _,.literal _⟩
    exact (Edge.endAt e a).joined
  | change s r => exact (Edge.change s r).joined
  | reverse s r => exact (Edge.change s r).joined.symm
  | last s => exact (Edge.last s).joined
  | more s => exact (Edge.last s).joined.symm
  | byCtor _ _ a b =>
    exact ⟨_,.byCtor a.choose_spec.1 (fun i => (b i).choose_spec.1),
      .byCtor a.choose_spec.2 (fun i => (b i).choose_spec.2)⟩
  | byCell _ _ _ a b c =>
    exact ⟨_,.byCell a.choose_spec.1 b.choose_spec.1 c.choose_spec.1,
      .byCell a.choose_spec.2 b.choose_spec.2 c.choose_spec.2⟩
  | marker h => exact ⟨_,.select h,.literal _⟩
  | unmark h => exact ⟨_,.literal _,.select h⟩

end JCA.Designated.Tracks
