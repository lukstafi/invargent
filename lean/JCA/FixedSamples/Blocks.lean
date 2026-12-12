import JCA.FixedSamples.Gather
import JCA.FixedSamples.Partition

namespace JCA.FixedSamples
open DAG Programs

variable {A V : Type} [DecidableEq A] [DecidableEq V]

abbrev Pair (V : Type) := V × V
abbrev Mid (V : Type) := V ⊕ Pair V
abbrev Endpoints (V : Type) := Pair V ⊕ Pair V

def midSpace (vs : Space V) : Space (Mid V) := vs.union vs.pairs
def endSpace (vs : Space V) : Space (Endpoints V) := vs.pairs.union vs.pairs

/-- Keep the vectors seen in a premise class and mark every pair
    whose two endpoints occur in that class. -/
def within (r : List V) : Mid V → Bool
  | .inl v => decide (v ∈ r)
  | .inr (v,w) => decide (v ∈ r) && decide (w ∈ r)

def has {T : Type} [DecidableEq T] (r : List T) (v : T) : Bool := decide (v ∈ r)

@[simp] theorem has_iff {T : Type} [DecidableEq T] (r : List T) (v : T) :
    has r v ↔ v ∈ r := by simp [has]

/-- Retain all premise pairs. Add a second set of pairs using the
    vectors from the whole joint class. -/
def finish (r : List (Mid V)) : Endpoints V → Bool
  | .inl p => has r (.inr p)
  | .inr (v,w) => has r (.inl v) && has r (.inl w)

variable (xs : Roster A) (vs : Space V) (d h : A → A) (ok : A → V → Bool)

def block (a b : A) := xs.items.filter fun x => decide (h x = a ∧ d x = b)

@[simp] theorem in_block (a b x : A) :
    x ∈ block xs d h a b ↔ h x = a ∧ d x = b :=
  by simp [block,xs.complete]

def offer (x : A) := vs.list.filter (ok x)
def mark (v w : V) := decide (v = w)

def fine (a b : A) := gather vs (offer vs ok) mark (block xs d h a b)
def middle (a : A) := gather (midSpace vs) (fine xs vs d h ok a) within xs.items
def tables := gather (endSpace vs) (middle xs vs d h ok) finish xs.items

/- The semantics below uses one global labelling of points. The
   computation above stores only rows over the finite palette. -/
def used (f : A → V) (a b : A) := summary vs mark (block xs d h a b) f
def joined (f : A → V) (a : A) :=
  summary (midSpace vs) within xs.items (used xs vs d h f a)
def recorded (f : A → V) :=
  summary (endSpace vs) finish xs.items (joined xs vs d h f)

theorem mem_used (f : A → V) (a b : A) (v : V) :
    v ∈ used xs vs d h f a b ↔ ∃ x, (h x = a ∧ d x = b) ∧ f x = v := by
  simp only [used,mem_summary,in_block,mark,decide_eq_true_eq]

theorem used_congr {f g : A → V} {a b : A}
    (same : ∀ x, h x = a → d x = b → f x = g x) :
    used xs vs d h f a b = used xs vs d h g a b := by
  apply List.filter_congr
  intro v _
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,in_block]
  exact exists_congr fun x => and_congr_right fun h => by rw [same _ h.1 h.2]

theorem joined_congr {f g : A → V} {a : A} (same : ∀ x, h x = a → f x = g x) :
    joined xs vs d h f a = joined xs vs d h g a := by
  have eq : used xs vs d h f a = used xs vs d h g a :=
    funext fun _ => used_congr xs vs d h (fun x hx _ => same x hx)
  rw [joined,joined,eq]

end JCA.FixedSamples
