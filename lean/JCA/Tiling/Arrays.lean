import JCA.Tiling.Compatible

namespace JCA.Tiling
open TwoObservations TwoObservations.Tree

abbrev Bits := List Bool

variable {X Y S T E C A B : Type}

/-- The values outside addresses of length d do not affect the tree. -/
def render : Nat → (Bits → Tree X) → Tree X
  | 0, f => f []
  | d+1, f => .fork (render d fun p => f (false::p)) (render d fun p => f (true::p))

theorem render_eq {d : Nat} {f g : Bits → Tree X} :
    render d f = render d g ↔ ∀ p : Bits, p.length = d → f p = g p := by
  induction d generalizing f g with
  | zero => simp [render]
  | succ d ih =>
    rw [render,render,Tree.fork.injEq,ih,ih]
    constructor
    · rintro ⟨h,k⟩ (_ | ⟨b,p⟩) len
      · contradiction
      · cases b
        · exact h p (Nat.succ.inj len)
        · exact k p (Nat.succ.inj len)
    · intro h
      exact ⟨fun p len => h _ (by simp [len]),fun p len => h _ (by simp [len])⟩

theorem render_map (g : X → Tree Y) (d : Nat) (f : Bits → Tree X) :
    observe g (render d f) = render d (fun p => observe g (f p)) := by
  induction d generalizing f <;> simp_all [render,observe]

theorem render_end (d : Nat) (f : Bits → Tree X) :
    render (d+1) f = render d fun p => .fork (f (p++[false])) (f (p++[true])) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [render,ih,ih]
    rfl

theorem render_first (d : Nat) (b : Bool) (f : Bits → Tree X) :
    render (d+1) f =
      let x := render d (fun p => f (b::p))
      let y := render d (fun p => f ((!b)::p))
      if b then .fork y x else .fork x y := by cases b <;> rfl

theorem typed_render (color : X → Prop) (f : Bits → X) (d : Nat)
    (allowed : ∀ p : Bits, p.length = d → color (f p)) :
    Typed color d (render d fun p => .label (f p)) := by
  induction d generalizing f with
  | zero => exact .leaf (allowed [] rfl)
  | succ d ih =>
    exact .node (ih (fun p => f (false::p)) (fun p len => allowed _ (by simp [len])))
                (ih (fun p => f (true::p)) (fun p len => allowed _ (by simp [len])))

theorem read_render {color : X → Prop} {d : Nat} {t : Tree X}
    (h : Typed color d t) (paint : Y → X) (allowed : Y → Prop)
    (read : ∀ x, color x → ∃ y, x = paint y ∧ allowed y) :
    ∃ f : Bits → Y, t = render d (fun p => .label (paint (f p))) ∧
      ∀ p : Bits, p.length = d → allowed (f p) := by
  induction h with
  | leaf ok =>
    obtain ⟨y,rfl,a⟩ := read _ ok
    exact ⟨fun _ => y,rfl,fun _ _ => a⟩
  | node _ _ ih jh =>
    obtain ⟨f,rfl,a⟩ := ih
    obtain ⟨g,rfl,b⟩ := jh
    let u : Bits → Y
      | [] => f []
      | false::p => f p
      | true::p => g p
    refine ⟨u,rfl,?_⟩
    rintro (_ | ⟨bit,p⟩) len
    · contradiction
    · cases bit
      · exact a p (Nat.succ.inj len)
      · exact b p (Nat.succ.inj len)

namespace Net
variable (N : Net S T E C A B)

def tiles (c : C) (d : Nat) (f : Bits → B) : Tree N.Input :=
  render d fun p => .label (.raw (.target c (f p)))

def letters (s : S) (f : Bits → A) : Tree N.Input :=
  render (N.sourceDepth s) fun p => .label (.raw (.source s (f p)))

theorem tiles_eq (c : C) (d : Nat) (f g : Bits → B) :
    N.tiles c d f = N.tiles c d g ↔ ∀ p : Bits, p.length = d → f p = g p := by
  simp [tiles,render_eq]

theorem tiles_typed (t : T) (f : Bits → B) :
    Typed (N.color (.target t)) (N.targetDepth t)
      (N.tiles (N.alphabet t) (N.targetDepth t) f) :=
  typed_render (N.color (.target t)) (fun p => .raw (.target (N.alphabet t) (f p))) _ fun _ _ => rfl

theorem letters_typed (s : S) (f : Bits → A)
    (ok : ∀ p : Bits, p.length = N.sourceDepth s → N.allowed s (f p)) :
    Typed (N.color (.source s)) (N.sourceDepth s) (N.letters s f) :=
  typed_render (N.color (.source s)) (fun p => .raw (.source s (f p))) _ fun p len => ⟨rfl,ok p len⟩

theorem read_tiles (t : T) (p : Tree N.Input)
    (h : Typed (N.color (.target t)) (N.targetDepth t) p) :
    ∃ f, p = N.tiles (N.alphabet t) (N.targetDepth t) f := by
  have decode : ∀ x, N.color (.target t) x →
      ∃ b, x = Input.raw (.target (N.alphabet t) b) ∧ True := by
    rintro (c | _ | _ | _) ok
    · cases c <;> simp_all [color,permits]
    all_goals exact ok.elim
  obtain ⟨f,eq,_⟩ := read_render h _ _ decode
  exact ⟨f,eq⟩

theorem read_letters (s : S) (p : Tree N.Input)
    (h : Typed (N.color (.source s)) (N.sourceDepth s) p) :
    ∃ f, p = N.letters s f ∧
      ∀ w : Bits, w.length = N.sourceDepth s → N.allowed s (f w) := by
  apply read_render h (fun a => .raw (.source s a)) (N.allowed s)
  rintro (c | _ | _ | _) ok
  · cases c <;> simp_all [color,permits]
    exact ok.1 ▸ ok.2
  all_goals exact ok.elim

theorem pointwise (e : E) (f : Bits → A) (g : Bits → B)
    (project : A → B) (eq : ∀ a, N.image e a = .one (project a))
    (depth : N.targetDepth (N.target e) = N.sourceDepth (N.source e)) :
    observe (N.applyMap e) (N.letters (N.source e) f) =
      N.tiles (N.alphabet (N.target e)) (N.targetDepth (N.target e)) g ↔
    ∀ p : Bits, p.length = N.sourceDepth (N.source e) → project (f p) = g p := by
  simp [letters,tiles,render_map,depth,render_eq,observe,applyMap,mapped,eq,paint]

theorem siblings (e : E) (f : Bits → A) (g : Bits → B) (pair : A → B × B)
    (eq : ∀ a, N.image e a = .pair (pair a).1 (pair a).2)
    (depth : N.targetDepth (N.target e) = N.sourceDepth (N.source e)+1) :
    observe (N.applyMap e) (N.letters (N.source e) f) =
      N.tiles (N.alphabet (N.target e)) (N.targetDepth (N.target e)) g ↔
    ∀ p : Bits, p.length = N.sourceDepth (N.source e) →
      (pair (f p)).1 = g (p++[false]) ∧ (pair (f p)).2 = g (p++[true]) := by
  unfold letters tiles
  rw [render_map,depth,render_end,render_eq]
  simp [observe,applyMap,mapped,eq,paint]

variable {N} {F : N.Facts}

/-- The same array instance, indexed by binary addresses. -/
structure Values (N : Net S T E C A B) (F : N.Facts) where
  src : S → Bits → A
  tgt : T → Bits → B
  legal : ∀ s p, p.length = N.sourceDepth s → N.allowed s (src s p)
  maps : ∀ e, observe (N.applyMap e) (N.letters (N.source e) (src (N.source e))) =
    N.tiles (N.alphabet (N.target e)) (N.targetDepth (N.target e)) (tgt (N.target e))
  facts : N.Holds F (N.view true) (fun t => N.tiles (N.alphabet t) (N.targetDepth t) (tgt t))

def Values.arrays (W : N.Values F) : N.Arrays F where
  src s := N.letters s (W.src s)
  tgt t := N.tiles (N.alphabet t) (N.targetDepth t) (W.tgt t)
  srcTyped s := N.letters_typed s _ (W.legal s)
  tgtTyped t := N.tiles_typed t _
  maps := W.maps
  facts := W.facts

noncomputable def Arrays.values (W : N.Arrays F) : N.Values F where
  src s := (N.read_letters s _ (W.srcTyped s)).choose
  tgt t := (N.read_tiles t _ (W.tgtTyped t)).choose
  legal s := (N.read_letters s _ (W.srcTyped s)).choose_spec.2
  maps e := by
    rw [← (N.read_letters _ _ (W.srcTyped _)).choose_spec.1,
        ← (N.read_tiles _ _ (W.tgtTyped _)).choose_spec]
    exact W.maps e
  facts := by
    have h : W.tgt = fun t => N.tiles (N.alphabet t) (N.targetDepth t)
        ((N.read_tiles t _ (W.tgtTyped t)).choose) :=
      funext fun t => (N.read_tiles t _ (W.tgtTyped t)).choose_spec
    rw [← h]
    exact W.facts

end Net
end JCA.Tiling
