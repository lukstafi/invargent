import JCA.Repeated.Position

namespace JCA.Repeated
open Branching Binary History Pattern Size Colouring LinearExamples

/-- A literal template, including the ground term to insert. -/
structure Single (X : Type) {S : Type} {r : S → Nat} (P : Padding r) where
  p : Nat
  premise : Eqn r (Names 6 p)
  inputs : Fin p → Tree r
  site : Position r (Names 6 p)
  word : X → Tree r

variable {S X : Type} {r : S → Nat} {P : Padding r}

namespace Single
variable (F : Single X P)

def equation (t : Tree r) : Eqn r (Names 6 F.p) :=
  ⟨hole (outputAt 6 F.p),F.site.put P t⟩

def asks (x : X) :=
  Prefix (U 6 F.p) [F.premise] [F.equation (F.word x)] [sample 6 F.inputs]

def split (x : X) :=
  Prefix (U 6 F.p) [F.premise] [F.equation (F.word x)] [splitSample 6 F.inputs]

def Correct (len : X → Nat) (accepts : X → Prop) :=
  (∀ x y, F.word x = F.word y → x = y) ∧
  (∃ b k : Nat, ∀ x, b + len x ≤ (F.word x).nodes ∧ (F.word x).nodes ≤ b + len x * k) ∧
  (blanks 6 F.inputs).count none = 2 ∧
  (∀ i, (blanks 6 F.inputs).count (some i) = 1) ∧
  ∀ x, (F.asks x ↔ accepts x) ∧ F.split x

theorem overhead : ∃ e : Nat, ∀ t, written [F.equation t] = e + t.nodes := by
  obtain ⟨n,h⟩ := F.site.overhead P
  exact ⟨1+n,fun t => by simp [Colouring.written,equation,Colouring.size,h,Nat.add_assoc]⟩

end Single

namespace Indexed

variable (P : Padding r) (F : Indexed X r) (len : X → Nat) (accepts : X → Prop)

theorem single (h : F.Correct accepts) (bound : Universal.WrittenLinear len F)
    (inj : ∀ x y, F.family.conclusion x = F.family.conclusion y → x = y)
    (empty : X) (zero : len empty = 0)
    (code : X → Tree r) (place : ∃ q : Position r (Names 6 F.width), ∀ x,
      [Eqn.mk (hole (outputAt 6 F.width)) (q.put P (code x))] = F.family.conclusion x) :
    ∃ G : Single X P, G.word = code ∧ G.Correct len accepts := by
  obtain ⟨q,ok⟩ := place
  let G : Single X P := ⟨F.width,merge P F.family.premise,F.family.inputs,q,code⟩
  have same (x : X) : [G.equation (G.word x)] = F.family.conclusion x := ok x
  refine ⟨G,rfl,?_,?_,saved_count _ _,data_count _,?_⟩
  · intro x y eq
    apply inj
    rw [← same,← same,eq]
  · obtain ⟨b,k,cost⟩ := bound
    obtain ⟨e,over⟩ := G.overhead
    refine ⟨(G.word empty).nodes,k,?_⟩
    intro x
    have first := cost empty
    rw [zero,← same,over,Nat.zero_mul] at first
    have curr := cost x
    rw [← same,over] at curr
    omega
  · intro x
    rw [Single.asks,Single.split,same]
    change (Prefix _ [merge P F.family.premise] _ _ ↔ _) ∧
      Prefix _ [merge P F.family.premise] _ _
    rw [prefix_merge,prefix_merge]
    exact ⟨(h x).1,(h x).2.2.1⟩

variable {A B U : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U]
  (D : Diagram A B U) (as : Cover A) (bs : Cover B) (us : Cover U) (input : X → T B)

theorem blank (h : (build D as bs us P input).Correct accepts)
    (bound : Universal.WrittenLinear len (build D as bs us P input))
    (inj : ∀ x y, input x = input y → x = y)
    (empty : X) (zero : len empty = 0) :
    ∃ G : Single X P, G.word = ground P D as bs us input ∧ G.Correct len accepts :=
  single P _ _ _ h bound (fun x y eq => inj x y (recovers D as bs us P input eq))
    empty zero _ (place P D as bs us input)

end Indexed
end JCA.Repeated
