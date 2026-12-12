import JCA.Turing.Time
import JCA.Turing.Language

namespace JCA.Turing

namespace Window

variable {Q A : Type} (M : Machine Q A)

/-- Simulate up to n executed instructions, including the test for
    termination immediately after the nth instruction. -/
def within : Nat → Window Q A → Bool
  | 0, x => (read M x).isNone
  | n+1, x =>
    match read M x with
    | none => true
    | some (q,a,d) => within n (x.move M.blank q a d)

theorem within_iff (n : Nat) (x : Window Q A) :
    within M n x = true ↔ ∃ m k, m ≤ n ∧ Count M x m k := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro z
      exact ⟨0,_,Nat.le_refl _,.halt (Option.isNone_iff_eq_none.mp z)⟩
    · rintro ⟨m,k,h,c⟩
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
      cases c with
      | halt no => simp [within,no]
  | succ n ih =>
    constructor
    · rw [within]
      split
      · next no => exact fun _ => ⟨0,_,Nat.zero_le _,.halt no⟩
      · next q a d yes =>
        intro t
        obtain ⟨m,k,le,c⟩ := (ih _).mp t
        exact ⟨_,_,Nat.succ_le_succ le,.step yes c⟩
    · rintro ⟨m,k,le,c⟩
      cases c with
      | halt no => simp [within,no]
      | step yes tail =>
        rw [within,yes]
        exact (ih _).mpr ⟨_,_,Nat.le_of_succ_le_succ le,tail⟩

end Window

namespace Machine
variable {Q A : Type} (M : Machine Q A)

def haltsBy (w : List A) (n : Nat) := Window.within M n (Window.initial M w)

theorem haltsBy_iff (w : List A) (n : Nat) :
    M.haltsBy w n = true ↔ ∃ m, m ≤ n ∧ M.Stops (M.input w) m := by
  rw [haltsBy,Window.within_iff]
  constructor
  · rintro ⟨m,k,le,c⟩
    exact ⟨m,le,(stops_iff M (Window.matches_input M w) m).mpr ⟨k,c⟩⟩
  · rintro ⟨m,le,t⟩
    obtain ⟨k,c⟩ := (stops_iff M (Window.matches_input M w) m).mp t
    exact ⟨m,k,le,c⟩

theorem halts_iff (w : List A) : M.Halts w ↔ ∃ n, M.haltsBy w n = true := by
  rw [← Window.input_iff, counted]
  constructor
  · rintro ⟨m,k,c⟩
    exact ⟨m,(Window.within_iff _ _ _).mpr ⟨m,k,Nat.le_refl _,c⟩⟩
  · rintro ⟨n,t⟩
    obtain ⟨m,k,_,c⟩ := (Window.within_iff _ _ _).mp t
    exact ⟨m,k,c⟩

end Machine

namespace Diagonal

def check (w : List Bool) (n : Nat) : Bool :=
  match decode w with
  | none => false
  | some p => p.machine.haltsBy (p.word w) n

theorem check_iff (p : Program) (n : Nat) :
    check p.encode n = true ↔
      ∃ m, m ≤ n ∧ p.machine.Stops (p.machine.input (p.word p.encode)) m := by
  simp [check,decode_encode,Machine.haltsBy_iff]

/-- A positive instance admits a natural number certificate, checked
    by unrolling the machine for that many steps. -/
theorem certificate {I : Type u} (make : Program → I) (yes : I → Prop)
    (equiv : ∀ p, yes (make p) ↔ p.Self) (w : List Bool) :
    question make yes w ↔ ∃ n, check w n = true := by
  cases e : decode w with
  | none => simp [question,preprocess,check,e]
  | some p =>
    obtain rfl := (decode_iff _ _).mp e
    rw [question_ok,equiv,Program.Self,Program.Accepts,Machine.halts_iff]
    simp [check,decode_encode]

end Diagonal
end JCA.Turing
