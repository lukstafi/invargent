import JCA.TwoRigid.Base

namespace JCA.TwoRigid.Spec
open Chains
variable {C S : Type} (P : Spec C S)

private theorem src_join (side : Bool) (l r : Data C) :
    P.join side (src l) (src r) = src (.fork l r) := by
  cases side <;> cases l <;> rfl

private theorem dst_join (side b : Bool) (l r : Data C) :
    P.join side (dst b l) (dst b r) = dst b (.fork l r) := by
  cases side <;> cases l <;> rfl

theorem read_src (side : Bool) (t : Data C) : P.read side (src t) = src t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change P.read side (.fork (src l) (src r)) = _
    rw [read,ih,jh,src_join]

theorem read_dst (side b : Bool) (t : Data C) : P.read side (dst b t) = dst b t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change P.read side (.fork (dst b l) (dst b r)) = _
    rw [read,ih,jh,dst_join]

private theorem src_split {u v : Raw C S} {x : Data C} (e : left u v = src x) :
    ∃ l r, x = .fork l r ∧ u = src l ∧ v = src r := by
  have branch : left u v = .fork u v ∨ ∃ b i, left u v = .leaf (.ok b i) := by
    unfold left
    split
    · split
      · exact .inr ⟨_,_,rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  rcases branch with eq | ⟨_,_,eq⟩ <;> rw [eq] at e
  · cases x with
    | leaf => contradiction
    | fork l r =>
      obtain ⟨a,b⟩ := Data.fork.inj e
      exact ⟨l,r,rfl,a,b⟩
  · cases x <;> cases e

private theorem dst_split {u v : Raw C S} {b : Bool} {x : Data C}
    (e : P.right u v = dst b x) :
    ∃ l r, x = .fork l r ∧ u = dst b l ∧ v = dst b r := by
  have branch : P.right u v = .fork u v ∨ ∃ i s, P.right u v = .leaf (.check i s) := by
    unfold right
    split
    · split
      · exact .inr ⟨_,_,rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  rcases branch with eq | ⟨_,_,eq⟩ <;> rw [eq] at e
  · cases x with
    | leaf => contradiction
    | fork l r =>
      obtain ⟨a,c⟩ := Data.fork.inj e
      exact ⟨l,r,rfl,a,c⟩
  · cases x <;> cases e

/-- Even when a view expands a single leaf into a tree, the tree has
    at least one output leaf and therefore determines its colour. -/
private theorem dst_eq {b d : Bool} {x y : Data C}
    (e : (dst b x : Raw C S) = dst d y) : b = d ∧ x = y := by
  induction x generalizing y with
  | leaf i =>
    cases y with
    | fork => contradiction
    | leaf j =>
      obtain ⟨same,rfl⟩ := Symbol.output.inj (Data.leaf.inj e)
      exact ⟨same,rfl⟩
  | fork l r ih jh =>
    cases y with
    | leaf => contradiction
    | fork a c =>
      obtain ⟨el,er⟩ := Data.fork.inj e
      obtain ⟨same,rfl⟩ := ih el
      rw [(jh er).2]
      exact ⟨same,rfl⟩

private theorem atom_emit {b : Bool} {a : Symbol C S} {x y : Data C}
    (l : P.atom false a = src x) (r : P.atom true a = dst b y) :
    Data.leaf a = inject (.emit b) x ∧ P.project b x = y := by
  cases x with
  | fork => cases a <;> cases l
  | leaf c =>
    cases a with
    | input | test => cases y <;> cases r
    | emit d j =>
      have same : j = c := Symbol.input.inj (Data.leaf.inj l)
      subst j
      obtain ⟨rfl,rfl⟩ := dst_eq r
      exact ⟨rfl,rfl⟩
    | _ => cases l

/-- A joint witness with a pure input reading and a pure b-output
    reading consists entirely of b-emitters in the shape of x. -/
theorem emit_unique {b : Bool} {t : Raw C S} {x y : Data C}
    (l : P.read false t = src x) (r : P.read true t = dst b y) :
    t = inject (.emit b) x ∧ P.project b x = y := by
  induction t generalizing x y with
  | leaf a => exact P.atom_emit l r
  | fork u v ih jh =>
    obtain ⟨x₁,x₂,rfl,l₁,l₂⟩ := src_split l
    obtain ⟨y₁,y₂,rfl,r₁,r₂⟩ := P.dst_split r
    obtain ⟨e₁,p₁⟩ := ih l₁ r₁
    obtain ⟨e₂,p₂⟩ := jh l₂ r₂
    rw [e₁,e₂,←p₁,←p₂]
    exact ⟨rfl,rfl⟩

theorem read_emit (b : Bool) (x : Data C) :
    P.read false (inject (.emit b) x) = src x ∧
    P.read true (inject (.emit b) x) = dst b (P.project b x) := by
  induction x with
  | leaf => exact ⟨rfl,rfl⟩
  | fork l r ih jh =>
    rw [inject,read,read,ih.1,jh.1,ih.2,jh.2,src_join,dst_join]
    exact ⟨rfl,rfl⟩

theorem emit_iff (b : Bool) (x y : Data C) :
    P.Linked (src x) (dst b y) ↔ P.project b x = y := by
  constructor
  · rintro ⟨_,l,r⟩
    exact (P.emit_unique l r).2
  · rintro rfl
    exact ⟨_,P.read_emit b x⟩

end JCA.TwoRigid.Spec
