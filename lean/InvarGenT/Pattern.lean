import InvarGenT.Obligation

namespace InvarGenT

/-- Ground types. Type and integer arguments are grouped separately.
    A tag may stand for an existential package with one constructor. -/
inductive Ty where
  | int (n : Int)
  | bool
  | arr (dom cod : Ty)
  | data (tag : Nat) (types : List Ty) (indices : List Int)

/-- A constructor declaration interpreted in the fixed model. Public
    arguments describe the result. Hidden arguments become available
    when a value is matched. Both may be products of sorts. -/
structure Ctor where
  arity : Nat
  Public : Type
  Hidden : Type
  result : Public → Ty
  datatype : ∀ a, ∃ tag ts ns, result a = .data tag ts ns
  guard : Public → Hidden → Prop
  field : Public → Hidden → Fin arity → Ty

abbrev Name := Nat
abbrev Bindings := List (Name × Ty)
abbrev Scheme := Ty → Prop
abbrev Env := Name → Scheme

def Env.push (Γ : Env) (x : Name) (s : Scheme) : Env :=
  fun y => if y = x then s else Γ y

def Env.extend (Γ : Env) (Δ : Bindings) : Env :=
  fun x t => match Δ.lookup x with
    | some u => t = u
    | none => Γ x t

def gather {n : Nat} (xs : Fin n → Bindings) : Bindings :=
  (List.ofFn xs).flatten

namespace Formula

/-- Finite conjunction, including the empty family. -/
def conjoin {α : Type u} (f : α → Formula) : List α → Formula
  | [] => .atom True
  | i :: is => .both (f i) (conjoin f is)

@[simp] theorem holds_conjoin {α : Type u} {f : α → Formula} {xs : List α} :
    (conjoin f xs).Holds ↔ ∀ x ∈ xs, (f x).Holds := by
  induction xs with
  | nil => simp [conjoin]
  | cons x xs ih => simp [conjoin, ih]

def each {n : Nat} (f : Fin n → Formula) := conjoin f (List.ofFn (fun i : Fin n => i))

@[simp] theorem holds_each {n : Nat} {f : Fin n → Formula} :
    (each f).Holds ↔ ∀ i, (f i).Holds := by
  simp [each, List.mem_ofFn]

end Formula

inductive Pat where
  | wild
  | bind (x : Name)
  | both (p q : Pat)
  | ctor (k : Ctor) (args : Fin k.arity → Pat)

namespace Pat

/-- The pattern fits the declared scrutinee type. A constructor may have
    no legal hidden arguments at a given public index. -/
inductive Fits : Pat → Ty → Prop where
  | wild (t) : Fits .wild t
  | bind (x t) : Fits (.bind x) t
  | both {p q t} : Fits p t → Fits q t → Fits (.both p q) t
  | ctor {k : Ctor} {args : Fin k.arity → Pat} (a : k.Public) :
      (∀ b, k.guard a b → ∀ i, Fits (args i) (k.field a b i)) →
      Fits (.ctor k args) (k.result a)

/-- Environment provided by one successful match. Unlike Fits, this
    judgment requires an actual instance satisfying the guard. -/
inductive Binds : Pat → Ty → Bindings → Prop where
  | wild (t) : Binds .wild t []
  | bind (x t) : Binds (.bind x) t [(x, t)]
  | both {p q t Δ Θ} : Binds p t Δ → Binds q t Θ → Binds (.both p q) t (Δ ++ Θ)
  | ctor {k : Ctor} {args : Fin k.arity → Pat} (a : k.Public) (b : k.Hidden)
      (fields : Fin k.arity → Bindings) : k.guard a b →
      (∀ i, Binds (args i) (k.field a b i) (fields i)) →
      Binds (.ctor k args) (k.result a) (gather fields)

/-- Downwards constraints from the proposed type, as in pat_fits. -/
def down : Pat → Ty → Formula
  | .wild, _ | .bind _, _ => .atom True
  | .both p q, t => .both (down p t) (down q t)
  | .ctor k args, t =>
    .ex fun a => .both (.atom (k.result a = t))
      (.all fun b => .imp (k.guard a b) (.each fun i => down (args i) (k.field a b i)))

/-- Upwards constraints as a relation on the resulting bindings.
    The local existential witnesses move to universal position when this
    relation occurs in the premise of a clause. -/
def up : Pat → Ty → Bindings → Prop
  | .wild, _, Δ => Δ = []
  | .bind x, t, Δ => Δ = [(x, t)]
  | .both p q, t, Δ => ∃ l r, Δ = l ++ r ∧ up p t l ∧ up q t r
  | .ctor k args, t, Δ =>
    ∃ a b fields, k.result a = t ∧ k.guard a b ∧ Δ = gather fields ∧
      ∀ i, up (args i) (k.field a b i) (fields i)

@[simp] theorem down_iff (p : Pat) (t : Ty) : (down p t).Holds ↔ Fits p t := by
  induction p generalizing t with
  | wild => exact ⟨fun _ => .wild _, fun _ => trivial⟩
  | bind => exact ⟨fun _ => .bind _ _, fun _ => trivial⟩
  | both p q ih jh =>
    simp only [down, Formula.Holds, ih, jh]
    constructor
    · exact fun h => .both h.1 h.2
    · rintro (_ | _ | ⟨hp, hq⟩)
      exact ⟨hp, hq⟩
  | ctor k args ih =>
    simp only [down, Formula.Holds, Formula.holds_each, ih]
    constructor
    · rintro ⟨a, rfl, h⟩
      exact .ctor a h
    · intro h
      cases h with
      | ctor a fields => exact ⟨a, rfl, fields⟩

@[simp] theorem up_iff (p : Pat) (t : Ty) (Δ : Bindings) : up p t Δ ↔ Binds p t Δ := by
  induction p generalizing t Δ with
  | wild =>
    constructor
    · rintro rfl
      exact .wild _
    · intro h; cases h; rfl
  | bind =>
    constructor
    · rintro rfl
      exact .bind _ _
    · intro h; cases h; rfl
  | both p q ih jh =>
    simp only [up, ih, jh]
    constructor
    · rintro ⟨l, r, rfl, hl, hr⟩
      exact .both hl hr
    · intro h
      cases h with
      | both hl hr => exact ⟨_, _, rfl, hl, hr⟩
  | ctor k args ih =>
    simp only [up, ih]
    constructor
    · rintro ⟨a, b, fields, rfl, guard, rfl, h⟩
      exact .ctor a b fields guard h
    · intro h
      cases h with
      | ctor a b fields guard h => exact ⟨a, b, fields, rfl, guard, rfl, h⟩

end Pat
end InvarGenT

namespace InvarGenT.Pat.Examples

-- Pack hides a nonnegative index. At a negative result index, Pack
-- still fits the type but supplies no possible environment to the body.
def pack : Ctor where
  arity := 1
  Public := Int
  Hidden := Int
  result n := .data 0 [] [n]
  datatype n := ⟨0, [], [n], rfl⟩
  guard n m := n = m ∧ 0 ≤ m
  field _ m _ := .int m

def unpack (x : Name) := Pat.ctor pack (fun _ => .bind x)

theorem fits_without_bindings :
    Fits (unpack 0) (.data 0 [] [-1]) ∧ ¬ ∃ Δ, Binds (unpack 0) (.data 0 [] [-1]) Δ := by
  constructor
  · exact .ctor (k := pack) (-1 : Int) (fun _ _ _ => .bind _ _)
  · simp only [← up_iff, unpack, up, pack, Ty.data.injEq, List.cons.injEq]
    rintro ⟨_, n, m, _, ⟨_, _, eq, _⟩, ⟨same, nn⟩, _⟩
    omega

end InvarGenT.Pat.Examples
