import JCA.GroupRun.Layout

namespace JCA.GroupRun
open Groups

variable {S H : Type} {rank : S → Nat} {n : Nat}

/-- All three premises and both nonempty conclusion positions.
    The number of coordinates follows from the number of groups. -/
structure Packet (rank : S → Nat) where
  n : Nat
  meet : Constraint rank (Fin (count n))
  pins : Constraint rank (Fin (count n))
  grouped : Constraint rank (Fin (count n))
  agree : Constraint rank (Fin (count n))
  sample : Constraint rank (Fin (count n))

namespace Packet
variable (p : Packet rank)

def D : Option Bool → Constraint rank (Fin (count p.n))
  | none => p.meet
  | some false => p.grouped
  | some true => p.sample

def C : Option Bool → Constraint rank (Fin (count p.n))
  | none => p.pins
  | some false => p.agree
  | some true => []

def Yes := HasAnswer p.D p.C

def order : List (Option Bool) := [none,some false,some true]

theorem cover (r) : r ∈ order := by
  rcases r with _|(_|_) <;> simp [order]

def size (alphabet : List S) := Direct.size alphabet order p.D p.C

end Packet

def convert (p : Problem rank) : Packet rank :=
  ⟨p.n,lift (p.d none),lift (p.c none),
    lift (p.d (some false)),lift (p.c (some false)),lift (p.d (some true))⟩

theorem renumber (d c : Option Bool → Clause rank n) (P : Fin (count n) → Pattern rank H) :
    Answers (lift ∘ d) (lift ∘ c) (inst P) ↔ Answers d c (inst (P ∘ index)) := by
  simp only [Answers,Function.comp_apply,lift_holds]
  constructor
  · intro h i
    obtain ⟨⟨v,⟨θ,eq⟩,ok⟩,rel⟩ := h i
    refine ⟨⟨v ∘ index,⟨θ,fun w => eq _⟩,ok⟩,?_⟩
    rintro _ ⟨ρ,e⟩
    rw [funext e]
    exact rel _ ⟨ρ,fun _ => rfl⟩
  · intro h i
    obtain ⟨⟨v,⟨θ,eq⟩,ok⟩,rel⟩ := h i
    rw [funext eq] at ok
    refine ⟨⟨_,⟨θ,fun _ => rfl⟩,ok⟩,?_⟩
    rintro v ⟨ρ,e⟩
    exact rel (v ∘ index) ⟨ρ,fun w => e _⟩

theorem convert_iff (p : Problem rank) (empty : p.c (some true) = []) :
    (convert p).Yes ↔ p.Yes := by
  classical
  have d : (convert p).D = lift ∘ p.d := by
    funext r; rcases r with _|(_|_) <;> rfl
  have c : (convert p).C = lift ∘ p.c := by
    funext r
    rcases r with _|(_|_) <;> try rfl
    rw [Function.comp_apply,empty]; rfl
  rw [Packet.Yes,Problem.Yes,d,c,answers_are_patterns none LowerRun.covered,
    answers_are_patterns none Groups.listed]
  constructor
  · rintro ⟨H,P,h⟩
    exact ⟨_,_,(renumber p.d p.c P).mp h⟩
  · rintro ⟨H,P,h⟩
    have positive (x : Fin (count p.n)) : 0 < p.n := by
      by_cases hz : p.n = 0
      · have := x.isLt
        simp [count,hz] at this
      · omega
    let Q (x : Fin (count p.n)) : Pattern rank H :=
      if yes : ∃ w, index w = x then P yes.choose
      else P (.z ⟨0,positive x⟩)
    have inv : Q ∘ index = P := by
      funext w
      have yes : ∃ t, index t = index w := ⟨w,rfl⟩
      simp only [Function.comp_apply,Q,dif_pos yes,injective yes.choose_spec]
    exact ⟨_,Q,(renumber p.d p.c Q).mpr (by rwa [inv])⟩

variable (s : Words.Signature rank) (b : Words.Letter rank)

def compile (es : Words.System (Words.Letter rank) (Fin n)) :=
  convert (Groups.compile s b es)

theorem reduction (mono : Monadic.Mono rank) (ne : s.g ≠ b)
    (es : Words.System (Words.Letter rank) (Fin n)) :
    (compile s b es).Yes ↔ Words.Solvable es :=
  (convert_iff (Groups.compile s b es) rfl).trans (Groups.reduction s b mono ne es)

end JCA.GroupRun
