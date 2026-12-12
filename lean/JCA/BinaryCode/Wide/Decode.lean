import JCA.BinaryCode.Wide.Encode

namespace JCA.BinaryCode.Branching
open RationalReplay

variable {S X Q : Type} {r : S → Nat} (L : Branching r)

theorem different : L.a ≠ L.f := by
  intro e
  have h := L.nullary
  rw [e] at h
  have := L.wide
  omega

def project {g : S} (e : g = L.f) (i : Fin (bit true)) : Fin (r g) :=
  ⟨i.val,by rw [e]; exact Nat.lt_of_lt_of_le i.isLt L.wide⟩

open Classical in
/-- Ignore the extra children of f. Every other constructor denotes the
    binary constant. This applies even to cyclic and malformed inputs. -/
noncomputable def restrict (g : S) (xs : Fin (r g) → Rational.Tree r) :
    Branch bit (Rational.Tree r) :=
  if e : g = L.f then ⟨true, fun i => xs (L.project e i)⟩
  else ⟨false,fun i => nomatch i⟩

noncomputable def step (t : Rational.Tree r) :=
  let h := Rational.Tree.cases t
  L.restrict h.choose h.choose_spec.choose

theorem step_node (g : S) (xs : Fin (r g) → Rational.Tree r) :
    L.step (Rational.Tree.node g xs) = L.restrict g xs := by
  have unique {f : S} {ys : Fin (r f) → Rational.Tree r}
      (eq : Rational.Tree.node g xs = Rational.Tree.node f ys) :
      L.restrict f ys = L.restrict g xs := by
    obtain ⟨rfl,e⟩ := Rational.Tree.node.inj eq
    cases eq_of_heq e
    rfl
  exact unique (Rational.Tree.cases _).choose_spec.choose_spec

noncomputable def decoder : Decoder r bit where
  step := L.step
  below := by
    intro t
    obtain ⟨g,xs,rfl⟩ := Rational.Tree.cases t
    rw [step_node,restrict]
    by_cases eq : g = L.f
    · rw [dif_pos eq]
      exact fun i => .child _ _ (L.project eq i)
    · rw [dif_neg eq]
      exact fun i => nomatch i

noncomputable def decode := L.decoder.decode

theorem decode_node (g : S) (xs : Fin (r g) → Rational.Tree r) :
    L.decode (.node g xs) = Rational.Tree.node (L.restrict g xs).1
      (fun i => L.decode ((L.restrict g xs).2 i)) := by
  rw [← L.step_node]
  exact L.decoder.unfold _

theorem decode_build (g : Bool) (xs : Fin (bit g) → Rational.Tree r) :
    L.decode (L.build g xs) = Rational.Tree.node g (L.decode ∘ xs) := by
  cases g with
  | false =>
    rw [build,decode_node,restrict,dif_neg L.different]
    apply congrArg (Rational.Tree.node (rank := bit) false)
    funext i; exact nomatch i
  | true =>
    rw [build,decode_node,restrict,dif_pos rfl]
    apply congrArg (Rational.Tree.node (rank := bit) true)
    funext i
    rcases Binary.Signature.two i with rfl | rfl <;> rfl

theorem decode_term (p : Term X) (v : X → Rational.Tree r) :
    L.decode (Rational.eval v (L.term p)) = Rational.eval (L.decode ∘ v) p := by
  induction p with
  | hole => rfl
  | node g args ih =>
    rw [eval_node,decode_build,Rational.eval]
    exact congrArg _ (funext ih)

theorem decode_port (p : Q → Pin bit X) (v : X → Rational.Tree r) (q : Q) :
    L.decode (ports (L.pin ∘ p) v q) = ports p (L.decode ∘ v) q :=
  L.decode_term (p q).term v

theorem decode_row {p : Q → Pin bit X} {C : Constraint bit (Q ⊕ X)}
    {v : X → Rational.Tree r} (h : Row (L.pin ∘ p) (L.map C) v) :
    Row p C (L.decode ∘ v) := by
  have env : Sum.elim (ports p (L.decode ∘ v)) (L.decode ∘ v) =
      L.decode ∘ Sum.elim (ports (L.pin ∘ p) v) v := by
    funext x
    cases x with
    | inl q => exact (L.decode_port p v q).symm
    | inr => rfl
  rw [Row,env]
  intro e he
  have eq := h _ (List.mem_map.mpr ⟨e,he,rfl⟩)
  rw [← L.decode_term,← L.decode_term]
  exact congrArg L.decode eq

theorem generated {l u : Q → Pin bit X} {v w : X → Rational.Tree r}
    {x y : Rational.Tree r}
    (h : Generated (ports (L.pin ∘ l) v) (ports (L.pin ∘ u) w) x y) :
    Generated (ports l (L.decode ∘ v)) (ports u (L.decode ∘ w)) (L.decode x) (L.decode y) := by
  let G := Generated (ports (L.pin ∘ l) v) (ports (L.pin ∘ u) w)
  let R := fun a b => ∃ s t, G s t ∧ a = L.decode s ∧ b = L.decode t
  refine ⟨R,⟨_,_,h,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨s,t,p,rfl,rfl⟩
  rcases p.cases with ⟨q,rfl,rfl⟩ | ⟨g,xs,ys,rfl,rfl,each⟩
  · exact .inl ⟨q,L.decode_port _ _ _,L.decode_port _ _ _⟩
  · right
    rw [decode_node,decode_node,restrict,restrict]
    by_cases eq : g = L.f
    · rw [dif_pos eq,dif_pos eq]
      exact ⟨true,_,_,rfl,rfl,fun i => ⟨_,_,each (L.project eq i),rfl,rfl⟩⟩
    · rw [dif_neg eq,dif_neg eq]
      exact ⟨false,_,_,rfl,rfl,fun i => nomatch i⟩

theorem backward {l u : Q → Pin bit X} {C D : Constraint bit (Q ⊕ X)}
    (h : Joint (L.pin ∘ l) (L.pin ∘ u) (L.map C) (L.map D)) : Joint l u C D := by
  obtain ⟨v,w,a,b,g⟩ := h
  exact ⟨_,_,L.decode_row a,L.decode_row b,fun x => L.generated (g x)⟩

end JCA.BinaryCode.Branching
