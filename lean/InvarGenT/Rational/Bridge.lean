import InvarGenT.Rational.Binders

namespace InvarGenT.Rational
open Symbolic (Form Request)
variable {A : Numbers}

def atom (a : Atom) : Code := fun _ d => (a.rename d.key).emit d.integers

def premises : List Atom → Code
  | [] => fun _ _ => .test (fun _ => True)
  | a :: as => fun Γ d => .both (atom a Γ d) (premises as Γ d)

def translate : Form (arithmetic A) → Code
  | .atom a => atom a
  | .top => fun _ _ => .test (fun _ => True)
  | .and p q => fun Γ d => .both (translate p Γ d) (translate q Γ d)
  | .imp ps q => fun Γ d => .imp (premises ps Γ d) (translate q Γ d)
  | .all xs p => negate (block xs (negate (translate p)))
  | .ex xs p | .satEx xs p => block xs (translate p)

theorem atom_iff (A : Numbers) (a : Atom) :
    Means A (atom a) (fun ρ => a.holds A (nums ρ) (ints ρ)) := by
  intro Γ d r σ ρ link
  unfold atom
  rw [Atom.emit_iff,Atom.rename_iff,link.1,link.2]

theorem premises_iff (A : Numbers) (ps : List Atom) :
    Means A (premises ps) (fun ρ => Symbolic.atoms (L := arithmetic A) () ρ ps) := by
  induction ps with
  | nil =>
    intro Γ d r σ ρ _
    simp [premises,Query.holds,Symbolic.atoms]
  | cons p ps ih =>
    intro Γ d r σ ρ link
    simp only [Symbolic.atoms,List.forall_mem_cons]
    exact and_congr (atom_iff A p d r σ ρ link) (ih d r σ ρ link)

theorem translate_iff (p : Form (arithmetic A)) :
    Means A (translate p) (fun ρ => Form.Holds () ρ p) := by
  induction p with
  | atom a => exact atom_iff A a
  | top => exact fun _ _ _ _ _ => Iff.rfl
  | and p q ih jh =>
    exact fun d r σ ρ m => and_congr (ih d r σ ρ m) (jh d r σ ρ m)
  | imp ps q ih =>
    intro Γ d r σ ρ m
    simp only [translate,Query.holds_imp,Form.holds_imp]
    exact imp_congr (premises_iff A ps d r σ ρ m) (ih d r σ ρ m)
  | all xs p ih => exact all_iff ih xs
  | ex xs p ih => exact block_iff ih xs
  | satEx xs p ih =>
    intro Γ d r σ ρ m
    simp only [Form.holds_satEx]
    exact (block_iff ih xs d r σ ρ m).trans ⟨fun h => ⟨(),h⟩,fun ⟨_,h⟩ => h⟩

def send : Request (arithmetic A) → Code
  | .counter q => fun Γ d => .both (premises q.premises Γ d) (.neg (translate q.goal Γ d))
  | .model p => translate p

theorem send_iff (r : Request (arithmetic A)) :
    (send r Integers .start).Sat A ↔ r.Sat := by
  have link (ρ : Env A) : Link A .start (nums ρ) (ints ρ) ρ := ⟨rfl,rfl⟩
  have join_link (x : Nat → A.V) (σ : Integers) : Link A .start x σ (join A x σ) :=
    ⟨(nums_join A _ _).symm,(ints_join A _ _).symm⟩
  cases r with
  | model p =>
    constructor
    · rintro ⟨σ,x,h⟩
      exact ⟨(),_,(translate_iff p _ _ _ _ (join_link x σ)).mp h⟩
    · rintro ⟨_,ρ,h⟩
      exact ⟨_,_,(translate_iff p _ _ _ _ (link ρ)).mpr h⟩
  | counter q =>
    constructor
    · rintro ⟨σ,x,hp,hq⟩
      exact ⟨(),_,(premises_iff A _ _ _ _ _ (join_link x σ)).mp hp,
        (not_congr (translate_iff q.goal _ _ _ _ (join_link x σ))).mp hq⟩
    · rintro ⟨_,ρ,hp,hq⟩
      exact ⟨_,_,(premises_iff A _ _ _ _ _ (link ρ)).mpr hp,
        (not_congr (translate_iff q.goal _ _ _ _ (link ρ))).mpr hq⟩

def front (A : Numbers) : Translation.Front A (arithmetic A.fractions) :=
  fun r =>
    let q := send r Integers .start
    ⟨Integers,q,send_iff r,q.facts,q.conservative⟩

/-- Soundness from the answer to each Real query. Every preprocessing
    step here, from the named-variable splitter through arithmetic
    transfer, has been discharged for this language. -/
theorem checked {raw : Request (arithmetic A.fractions) → Symbolic.Result}
    (solver : ∀ r, Accurate ((send r Integers .start).Sat A) (raw r))
    {p : Form (arithmetic A.fractions)}
    (ok : Symbolic.check (constants A.fractions) (Translation.solve (front A) raw) p)
    (ρ : Env A.fractions) :
    Form.Holds () ρ p :=
  Translation.checked (front := front A) solver ok () ρ

end InvarGenT.Rational
