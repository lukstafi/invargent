import JCA.Repeated.StackWrite

namespace JCA.Repeated.Stacks
open History History.T

variable {Q A : Type}

def Column (e : Event Q A) (f : Field) (t : T (Glyph Q A)) :=
  ∃ xs, Fits (get e.2 f) xs ∧ t = strip e f xs

def Pending (e : Event Q A) : Phase → T (Glyph Q A) → Prop
  | .wantL, t => t = atom (.control e)
  | .wantR, t => ∃ x y, t = pair x y ∧ x = atom (.control e) ∧ Column e .l y
  | .wantX, t => ∃ x y, t = pair x y ∧ Pending e .wantR x ∧ Column e .r y
  | .wantY, t => ∃ x y, t = pair x y ∧ Pending e .wantX x ∧ Column e .x y
  | .wantK, t => ∃ x y, t = pair x y ∧ Pending e .wantY x ∧ Column e .y y
termination_by p _ => match p with
  | .wantL => 0
  | .wantR => 1
  | .wantX => 2
  | .wantY => 3
  | .wantK => 4

namespace Engine
variable (E : Engine Q A)

def Meaning (t : T (Glyph Q A)) : State Q A → Prop
  | .bad => True
  | .sym => ∃ a, t = atom (.sym a)
  | .column e f => Column e f t
  | .expect e p => Pending e p t
  | .move => ∃ e xs, Agrees e xs ∧ t = record e xs
  | .list => ∀ v, t.bind (E.image false) = pair (visible v) (t.bind (E.image true)) → E.Runs v

theorem end_record {e : Event Q A} {a b : T (Glyph Q A)}
    (h : Pending e .wantK a) (z : Column e .k b) : E.Meaning (pair a b) .move := by
  simp only [Pending] at h
  obtain ⟨_,_,rfl,⟨_,_,rfl,⟨_,_,rfl,⟨_,_,rfl,rfl,l⟩,r⟩,x⟩,y⟩ := h
  obtain ⟨l,hl,rfl⟩ := l
  obtain ⟨r,hr,rfl⟩ := r
  obtain ⟨x,hx,rfl⟩ := x
  obtain ⟨y,hy,rfl⟩ := y
  obtain ⟨k,hk,rfl⟩ := z
  exact ⟨e,⟨l,r,x,y,k⟩,⟨hl,hr,hx,hy,hk⟩,rfl⟩

theorem advance_ok {e : Event Q A} {a b : T (Glyph Q A)} {p f}
    (h : Pending e p a) (z : Column e f b) : E.Meaning (pair a b) (advance e p f) := by
  cases p <;> cases f <;> simp only [advance,Meaning] <;> try trivial
  · simp only [Pending] at h ⊢; exact ⟨a,b,rfl,h,z⟩
  · simp only [Pending] at h ⊢; exact ⟨a,b,rfl,h,z⟩
  · simp only [Pending] at h ⊢; exact ⟨a,b,rfl,h,z⟩
  · simp only [Pending] at h ⊢; exact ⟨a,b,rfl,h,z⟩
  · exact E.end_record h z

theorem join {a b : T (Glyph Q A)}
    (h : E.Meaning a .move) (z : E.Meaning b .list) : E.Meaning (pair a b) .list := by
  obtain ⟨e,xs,ok,rfl⟩ := h
  intro v eq
  rw [bind_pair,bind_pair,read_record,read_record] at eq
  obtain ⟨start,tail⟩ := T.pair.inj eq
  rw [← visible_inj start]
  apply Runs.more
  rw [show E.side false e = first e from rfl,E.transition ok]
  exact z _ tail

variable [DecidableEq A] [DecidableEq Q]

theorem combine_ok {a b : T (Glyph Q A)} {p q}
    (h : E.Meaning a p) (g : E.Meaning b q) : E.Meaning (pair a b) (combine p q) := by
  unfold combine
  split
  · rename_i e f
    split
    · rename_i yes
      obtain ⟨v,rfl⟩ := h
      obtain ⟨xs,_,rfl⟩ := g
      refine ⟨xs ++ [v],?_,?_⟩
      · intro bad; rw [bad] at yes; contradiction
      · simp [strip]
    · trivial
  · split
    · rename_i eq; cases eq; exact E.advance_ok h g
    · trivial
  · exact E.join h g
  · trivial

theorem read (t : T (Glyph Q A)) : E.Meaning t (parse t) := by
  induction t with
  | pair _ _ ih jh => exact E.combine_ok ih jh
  | atom a =>
    cases a with
    | sym a => exact ⟨a,rfl⟩
    | control e => exact (by change Pending e .wantL _; rw [Pending])
    | tip e f => exact ⟨[],fun _ => rfl,rfl⟩
    | last =>
      intro v eq
      rw [← (show E.stop = v from visible_inj (T.pair.inj eq).1)]
      exact .done

theorem shift (v : Frame Q A) : E.diagram.Shift (visible v) ↔ E.Runs v := by
  refine ⟨?_,E.forward⟩
  rintro ⟨t,ok,eq⟩
  have h := E.read t
  rw [show parse t = .list from ok] at h
  exact h _ eq

end Engine
end JCA.Repeated.Stacks
