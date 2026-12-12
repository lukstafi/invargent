import InvarGenT.Progress.Machine

namespace InvarGenT.Progress

private theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some

private def sequence {α : Type} : {n : Nat} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | _+1, xs => do
    let x ← xs 0
    let tail ← sequence (fun i => xs i.succ)
    pure (Fin.cases x tail)

private theorem sequence_iff {α : Type} {n : Nat} {xs : Fin n → Option α} {ys : Fin n → α} :
    sequence xs = some ys ↔ ∀ i, xs i = some (ys i) := by
  induction n with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i,fun _ => congrArg some (funext fun i => Fin.elim0 i)⟩
  | succ n ih =>
    simp only [sequence,bind_some,Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨x,hx,z,hz,rfl⟩ i
      induction i using Fin.cases with
      | zero => exact hx
      | succ i => exact ih.mp hz i
    · intro h
      refine ⟨ys 0,h 0,fun i => ys i.succ,ih.mpr (fun i => h i.succ),funext fun i => ?_⟩
      induction i using Fin.cases <;> rfl

open Runtime
namespace Machine
variable {V : Type} (M : Machine V) {s : Scope}

def unpack (k : Ctor) (v : V) : Option (Fin k.arity → V) :=
  match M.heap v with
  | .block j fields =>
    if M.tag k = M.tag j then
      if h : k.arity = j.arity then some (fun i => fields (Fin.cast h i)) else none
    else none
  | _ => none

/-- The executable matcher needs only small constructor tags, even
    though declarations in the model contain arbitrary functions. -/
def probe : Pat → V → Option (Locals V)
  | .wild, _ => some []
  | .bind x, v => some [(x,v)]
  | .both p q, v => do
    let a ← probe p v
    let b ← probe q v
    pure (a ++ b)
  | .ctor k ps, v => do
    let fields ← M.unpack k v
    let parts ← sequence fun i => probe (ps i) (fields i)
    pure (List.ofFn parts).flatten

variable {M} (mem : M.Storage s)
include mem

theorem unpack_iff {k : Ctor} (known : s.ctor k) {v fields} :
    M.unpack k v = some fields ↔ M.heap v = .block k fields := by
  constructor
  · unfold unpack
    cases h : M.heap v with
    | block j vs =>
      by_cases eq : M.tag k = M.tag j
      · have same := mem.distinct known (mem.known _ _ _ h) eq
        subst j
        simp
      · simp [eq]
    | _ => simp
  · intro eq
    simp [unpack,eq]

theorem probe_iff {p : Pat} (known : s.pattern p) {v vs} :
    M.probe p v = some vs ↔ Matches M.heap p v vs := by
  induction p generalizing v vs with
  | wild =>
    constructor
    · intro h
      cases h
      exact .wild _
    · intro h; cases h; rfl
  | bind x =>
    constructor
    · intro h
      cases h
      exact .bind _ _
    · intro h; cases h; rfl
  | both p q left right =>
    simp only [probe,bind_some,Option.pure_def,Option.some.injEq,
      left known.1,right known.2]
    constructor
    · rintro ⟨_,a,_,b,rfl⟩
      exact .both a b
    · intro h
      cases h with
      | both a b => exact ⟨_,a,_,b,rfl⟩
  | ctor k ps ih =>
    simp only [probe,bind_some,Option.pure_def,Option.some.injEq,
      unpack_iff mem known.1,sequence_iff]
    constructor
    · rintro ⟨_,eq,_,h,rfl⟩
      exact .block eq fun i => (ih i (known.2 i)).mp (h i)
    · intro h
      cases h with
      | block eq fields => exact ⟨_,eq,_,fun i => (ih i (known.2 i)).mpr (fields i),rfl⟩

theorem misses {p : Pat} (known : s.pattern p) {v} :
    M.probe p v = none ↔ ∀ vs, ¬ Matches M.heap p v vs := by
  simp only [← probe_iff mem known]
  cases M.probe p v <;> simp

end Machine
end InvarGenT.Progress
