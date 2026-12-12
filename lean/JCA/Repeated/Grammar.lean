import JCA.Repeated.Invariants

/- A shifted pair of projections. The checker accepts a tree of move
   records. Its two homomorphisms read respectively the configurations
   before and after the moves. Only the initial configuration varies. -/
namespace JCA.Repeated.History
open T Binary

structure Diagram (A B U : Type) where
  leaf : A → U
  node : U → U → U
  good : U
  image : Bool → A → T B

variable {A B U : Type}

/-- The two projections have separate copies of the move alphabet.
    The third copy supplies a common history for their agreement tests. -/
abbrev Role := Option Bool

inductive Label (A B U : Type) where
  | mark (r : Role) (a : A)
  | state (r : Role) (u : U)
  | copy (b : Bool) (a : A)
  | out (z : B)
  deriving DecidableEq

abbrev Point (A B U : Type) := T (Label A B U)

def sides : Cover Bool := ⟨[false,true],by intro b; cases b <;> simp⟩
def roles := alphabet sides

def letters (a : Cover A) (b : Cover B) (u : Cover U) : Cover (Label A B U) where
  items :=
    roles.items.flatMap (fun i => a.items.map (Label.mark i) ++ u.items.map (Label.state i)) ++
    sides.items.flatMap (fun i => a.items.map (Label.copy i)) ++ b.items.map Label.out
  complete v := by
    cases v <;> simp [roles.complete,sides.complete,a.complete,b.complete,u.complete]

namespace Diagram
open Label

variable (D : Diagram A B U)

def Shift (start : T B) :=
  ∃ t : T A, t.fold D.leaf D.node = D.good ∧
    t.bind (D.image false) = pair start (t.bind (D.image true))

inductive Rule : Point A B U → Point A B U → Prop
  | leaf (r : Role) (a : A) :
      Rule (atom (mark r a)) (atom (state r (D.leaf a)))
  | branch (r : Role) (u v : U) :
      Rule (pair (atom (state r u)) (atom (state r v))) (atom (state r (D.node u v)))
  | side (i : Bool) (a : A) :
      Rule (atom (mark (some i) a)) (atom (copy i a))
  | center (i : Bool) (a : A) :
      Rule (atom (mark none a)) (atom (copy i a))
  | project (i : Bool) (a : A) :
      Rule (atom (mark (some i) a)) ((D.image i a).map out)

variable (a : Cover A) (u : Cover U)

def checks : Table (Label A B U) :=
  roles.items.flatMap fun r =>
    a.items.map (fun x => (atom (mark r x),atom (state r (D.leaf x)))) ++
    u.items.flatMap fun p => u.items.map fun q =>
      (pair (atom (state r p)) (atom (state r q)),atom (state r (D.node p q)))

def images : Table (Label A B U) :=
  sides.items.flatMap fun i => a.items.flatMap fun x =>
    [(atom (mark (some i) x),atom (copy i x)),
     (atom (mark none x),atom (copy i x)),
     (atom (mark (some i) x),(D.image i x).map out)]

def table := D.checks a u ++ D.images a

theorem rule_iff {x y : Point A B U} :
    (x,y) ∈ D.table a u ↔ D.Rule x y := by
  rw [table,List.mem_append]
  simp only [checks,images,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,
    or_false,roles.complete,sides.complete,a.complete,u.complete,true_and,List.mem_append]
  constructor
  · rintro (⟨r,(⟨z,e⟩|⟨p,q,e⟩)⟩|⟨i,z,(e|e|e)⟩)
    · cases e; exact .leaf _ _
    · cases e; exact .branch _ _ _
    · cases e; exact .side _ _
    · cases e; exact .center _ _
    · cases e; exact .project _ _
  · intro h
    cases h with
    | leaf r x => exact .inl ⟨r,.inl ⟨x,rfl⟩⟩
    | branch r p q => exact .inl ⟨r,.inr ⟨p,q,rfl⟩⟩
    | side i x => exact .inr ⟨i,x,.inl rfl⟩
    | center i x => exact .inr ⟨i,x,.inr (.inl rfl)⟩
    | project i x => exact .inr ⟨i,x,.inr (.inr rfl)⟩

theorem safe : Safe (D.table a u) := by
  intro s t v m
  cases (D.rule_iff a u).mp m with
  | branch =>
    refine ⟨_,rfl,?_⟩
    intro y h
    cases (D.rule_iff a u).mp h

end Diagram
end JCA.Repeated.History
