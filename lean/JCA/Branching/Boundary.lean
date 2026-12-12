import JCA.Branching.Counterexample
import JCA.Branching.Pack
import JCA.Strategy

namespace JCA.Branching.Counterexample
open Pattern Binary.Signature

variable {S : Type} {r : S → Nat} (P : Padding r)

def D₂ (row : Bool) := packed (D row)
def C₂ (row : Bool) := packed (C row)

theorem ordinary (big : 3 ≤ r P.f) :
    ¬ HasAnswer D₂ C₂ ∧ HasAnswer (P.rows D₂) (P.rows C₂) :=
  ⟨fun h => impossible ((packed_iff D C).mp h),
   (Frames.packed_iff P.pad_keeps D C).mpr (possible P big)⟩

/-- The first row alone suffices under ∀ h₁ h₂ h₃ ∃ x. -/
def U (i : Fin 4) := i < 3
def test : Constraint arity (Fin 4) := [⟨hole 3, lift b⟩]
def force : Constraint arity (Fin 4) :=
  [⟨hole 0,lift atom⟩,⟨hole 1,lift atom⟩,⟨hole 2,lift atom⟩]

theorem pre₁ (g : Fin 4 → T) : Holds test g ↔ g 3 = b := by
  simp [test,Holds,eval]

theorem post₁ (g : Fin 4 → T) :
    Holds force g ↔ g 0 = atom ∧ g 1 = atom ∧ g 2 = atom := by
  simp [force,Holds,eval]

theorem impossible₁ :
    ¬ HasPrefixAnswer U (fun _ : Unit => test) (fun _ => force) := by
  intro h
  obtain ⟨B,scope,answer⟩ := (term_strategy U source test force).mp h
  obtain ⟨⟨g,⟨ω,eq⟩,pre⟩,rel⟩ := (checks_iff source _ _ _).mp answer
  have one := (pre₁ g).mp pre
  rw [eq 3] at one
  have forced (θ : Fin 4 → T) (hit : (B 3).eval θ = b) :
      θ 0 = atom ∧ θ 1 = atom ∧ θ 2 = atom := by
    let q := fun z => (B z).eval θ
    have yes := (post₁ q).mp (rel q ⟨θ,fun _ => rfl⟩ ((pre₁ q).mpr hit))
    unfold q at yes
    rw [scope.1 0 (by unfold U; decide),scope.1 1 (by unfold U; decide),
      scope.1 2 (by unfold U; decide)] at yes
    exact yes
  exact at_most_two (u := 0) (v := 1) (w := 2) (by decide) (by decide) (by decide) one
    (needed one fun θ h => (forced θ h).1) (needed one fun θ h => (forced θ h).2.1)
    (needed one fun θ h => (forced θ h).2.2)

def body (q : Pattern r (Fin 4)) (i : Fin 4) : Pattern r (Fin 4) := if i = 3 then q else hole i

theorem fresh (q : Pattern r (Fin 4)) : Fresh U (body q) := by
  intro i hi
  unfold U at hi
  refine ⟨i,if_neg (by omega),?_⟩
  intro j lt occ
  rw [body,if_neg (show j ≠ 3 by omega)] at occ
  have : i = j := occ
  omega

variable (F : Frames arity r)

theorem pre₁_pad (g : Fin 4 → Tree r) : Holds (F.translate test) g ↔ g 3 = F.tree b := by
  simp [Frames.translate,Holds,test,Frames.eqn,padded_ground,Frames.term,eval]

theorem post₁_pad (g : Fin 4 → Tree r) : Holds (F.translate force) g ↔
    g 0 = F.tree atom ∧ g 1 = F.tree atom ∧ g 2 = F.tree atom := by
  simp [Frames.translate,Holds,force,Frames.eqn,padded_ground,Frames.term,eval]

theorem answer₁ (A : Alphabet r) (cap : Captures F) :
    HasPrefixAnswer U (fun _ : Unit => F.translate test) (fun _ => F.translate force) := by
  obtain ⟨q,h⟩ := cap (0 : Fin 4) 1 2
  apply (prefix_patterns _ A _ _).mpr
  refine ⟨Fin 4,body q,fresh q,fun _ => ⟨?_,?_⟩⟩
  · let ω : Fin 4 → Tree r := fun _ => F.tree atom
    exact ⟨_,⟨ω,fun _ => rfl⟩,(pre₁_pad F _).mpr ((h ω).mpr ⟨rfl,rfl,rfl⟩)⟩
  · rintro g ⟨θ,eq⟩ hit
    rw [pre₁_pad,eq 3] at hit
    rw [post₁_pad,funext eq]
    exact (h θ).mp hit

theorem possible₁ (big : 3 ≤ r P.f) :
    HasPrefixAnswer U (fun _ : Unit => P.pad.translate test) (fun _ => P.pad.translate force) :=
  answer₁ P.pad P.alphabet (pad_captures P big)

def D₁ (_ : Unit) := packed test
def C₁ (_ : Unit) := packed force

theorem quantified (big : 3 ≤ r P.f) :
    ¬ HasPrefixAnswer U D₁ C₁ ∧ HasPrefixAnswer U (P.rows D₁) (P.rows C₁) := by
  refine ⟨?_,(Frames.prefix_packed_iff P.pad_keeps U (fun _ => test) (fun _ => force)).mpr
    (possible₁ P big)⟩
  intro h
  have test' := Frames.prefix_packed_iff (id_keeps arity) U (fun _ : Unit => test) (fun _ => force)
  simp only [id_translate] at test'
  exact impossible₁ (test'.mp h)

end JCA.Branching.Counterexample

namespace JCA.Branching.Padding
open Binary.Signature Counterexample

variable {S : Type} {r : S → Nat} (P : Padding r)

/-- Constant padding reflects ordinary answer existence for all instances
    exactly in arity two. Two single-equation rows suffice to see it. -/
theorem ordinary_boundary :
    (∀ D C : Bool → Constraint arity Name,
      (∀ b, (D b).length = 1 ∧ (C b).length = 1) →
      HasAnswer (P.rows D) (P.rows C) → HasAnswer D C) ↔ r P.f = 2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    have pair := ordinary P (by have := P.branch; omega)
    exact pair.1 (h D₂ C₂ (fun _ => ⟨rfl,rfl⟩) pair.2)
  · exact fun eq D C _ => (P.extension eq D C).mp

/-- With a prefix one single-equation row already witnesses the same
    boundary. Three inputs precede one output. -/
theorem prefix_boundary :
    (∀ D C : Unit → Constraint arity (Fin 4),
      (D ()).length = 1 → (C ()).length = 1 →
      HasPrefixAnswer U (P.rows D) (P.rows C) → HasPrefixAnswer U D C) ↔ r P.f = 2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    have pair := quantified P (by have := P.branch; omega)
    exact pair.1 (h D₁ C₁ rfl rfl pair.2)
  · exact fun eq D C _ _ => (P.prefix_extension eq U D C).mp

end JCA.Branching.Padding

namespace JCA.Branching.Counterexample
open Binary.Signature

variable {S : Type} {r : S → Nat} (F : Frames arity r)

/-- A different constructor context cannot repair constant padding
    on a signature with a single constant and no binary constructor.
    Both arguments must be retained and the constant mapped literally. -/
theorem obstruction (keep : F.Keeps) (unique : Sole (F.tree atom)) (none : NoBinary r) :
    ¬ HasAnswer D₂ C₂ ∧
      HasAnswer (fun i => F.translate (D₂ i)) (fun i => F.translate (C₂ i)) :=
  ⟨fun h => impossible ((packed_iff D C).mp h),
    (Frames.packed_iff keep D C).mpr (answer F (captures F keep unique none))⟩

theorem prefix_obstruction (A : Alphabet r) (keep : F.Keeps) (unique : Sole (F.tree atom))
    (none : NoBinary r) :
    ¬ HasPrefixAnswer U D₁ C₁ ∧
      HasPrefixAnswer U (fun i => F.translate (D₁ i)) (fun i => F.translate (C₁ i)) := by
  refine ⟨?_,(Frames.prefix_packed_iff keep U (fun _ => test) (fun _ => force)).mpr
    (answer₁ F A (captures F keep unique none))⟩
  intro h
  have test' := Frames.prefix_packed_iff (id_keeps arity) U (fun _ : Unit => test) (fun _ => force)
  simp only [id_translate] at test'
  exact impossible₁ (test'.mp h)

end JCA.Branching.Counterexample

namespace JCA.Branching
open Binary.Signature

variable {S : Type} {r : S → Nat}

open Pattern Counterexample

/-- Reflection itself forces an interpretation to retain each argument.
    Otherwise two ground terms differing there would become equal. -/
theorem keeps_of_reflection (F : Frames arity r)
    (reflect : ∀ D C : Bool → Constraint arity Name,
      (∀ b, (D b).length = 1 ∧ (C b).length = 1) →
      HasAnswer (fun i => F.translate (D i)) (fun i => F.translate (C i)) → HasAnswer D C) :
    F.Keeps := by
  rintro (_|_) i
  · exact nomatch i
  apply Classical.byContradiction
  intro missing
  let u : Fin (arity true) → Term Name := fun _ => lift atom
  let v : Fin (arity true) → Term Name := fun j => if j = i then lift b else lift atom
  let E : Bool → Constraint arity Name := fun _ => [⟨node true u,node true v⟩]
  have eq : F.term (node true u) = F.term (node true v) := by
    rw [Frames.term,Frames.term]
    apply congr_sub
    intro j present
    have ne : j ≠ i := fun e => missing (e ▸ present)
    simp [u,v,ne]
  have ok : HasAnswer (fun i => F.translate (E i)) (fun i => F.translate (E i)) := by
    refine ⟨Empty,[],fun _ => ⟨⟨fun _ => F.tree atom,⟨Empty.elim,?_⟩,?_⟩,fun _ _ h => h⟩⟩
    · intro _ h; cases h
    · simp [E,Holds,Frames.translate,Frames.eqn,eq]
  obtain ⟨_,_,h⟩ := reflect E E (fun _ => ⟨rfl,rfl⟩) ok
  obtain ⟨g,_,sat⟩ := (h false).1
  have same := sat ⟨node true u,node true v⟩ (.head [])
  have hit := congrFun (eq_of_heq (Tree.node.inj same).2) i
  exact a_ne_b (by simpa [u,v] using hit)

/-- Reflection for *all* ordinary instances by a literal-preserving
    interpretation is possible exactly when the target with one constant
    contains a binary symbol. -/
theorem literal_reflection (a : S) (zero : r a = 0) (unique : ∀ s, r s = 0 → s = a) :
    (∃ F : Frames arity r, Sole (F.tree atom) ∧
      ∀ {I V : Type} (D C : I → Constraint arity V),
        (HasAnswer (fun i => F.translate (D i)) (fun i => F.translate (C i)) ↔ HasAnswer D C)) ↔
      ∃ s, r s = 2 := by
  constructor
  · rintro ⟨F,lit,reflect⟩
    have keep := keeps_of_reflection F (fun D C _ => (reflect D C).mp)
    apply Classical.byContradiction
    intro no
    have bad := Counterexample.obstruction F keep lit (fun s eq => no ⟨s,eq⟩)
    exact bad.1 ((reflect _ _).mp bad.2)
  · rintro ⟨s,eq⟩
    let P : Padding r := ⟨a,s,zero,Nat.le_of_eq eq.symm⟩
    refine ⟨P.pad,?_,fun D C => P.extension eq D C⟩
    intro f hf args
    have ef := unique f hf
    subst f
    unfold atom
    rw [Frames.tree]
    change Tree.node P.a _ = Pattern.eval _ P.null
    rw [Padding.null,Pattern.eval]
    congr 1; funext i; exact (P.zeroElim i).elim

end JCA.Branching
