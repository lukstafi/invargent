import JCA.Designated.JointSearch
import JCA.Designated.Reduction
import JCA.Designated.Separation
import JCA.Designated.TailOne

namespace JCA.Designated.Controls
open Pattern

def rank : Bool → Nat
  | false => 0
  | true => 1

def base : Tree rank := .node false Fin.elim0

def sig : Alphabet rank := ⟨base,false,true,by decide⟩

theorem all (b : Bool) : b ∈ [false,true] := by cases b <;> simp

abbrev U : Mask 3 := fun i => i ≠ 1
abbrev K : Mask 3 := fun i => i = 2
abbrev carrier : Comparison 3 := fun _ j => j = 1
abbrev denied : Mask 3 := fun _ => False
abbrev nothing : Comparison 3 := fun _ _ => False

def C : System rank 3 := [⟨hole 1,hole 0⟩,⟨hole 2,hole 0⟩]

/-- ∀ h. ∃ e. ∀ k. The witness for k may read e alone.
    The direct game rejects it. The carrier-aware solver accepts it. -/
example : ¬ PublicClosed U K carrier := by decide

example : (fast U K (reads carrier denied) [] base (embed C)).isSome = false := by decide

example : (find U K (reads carrier denied) [] base (embed C)).isSome = true := by decide

example : (find U K (reads nothing denied) [] base (embed C)).isSome = false := by decide

example : (answer U K (reflexive U) K .both [] C carrier denied base [false,true]).isSome := by
  decide

example : HasLead U K (reflexive U) K .both (fun _ : Unit => []) (fun _ => C) carrier denied := by
  rw [← leadOne_inputs U K _ K _ [] C _ _ base _ sig all (by simp [InputOnly])]
  decide

example : ¬ HasLead U K (reflexive U) K .both (fun _ : Unit => []) (fun _ => C)
    nothing denied := by
  rw [← top_check sig ((escape_iff U K (reflexive U) sig .both (embed C)).mp (by decide))]
  decide

example : escape U K (strict U) .weak (embed C) = false := by decide
example : escape U K (reflexive U) .both (embed C) = true := by decide

/-- Treat e as a substituted universal too. Replacing e with h does
    not rewrite the original e inside the witness for k. -/
abbrev both : Mask 3 := fun i => i ≠ 0
abbrev everyone : Mask 3 := fun _ => True
abbrev anyName : Comparison 3 := fun _ _ => True

def simultaneous : Witness rank 3 Empty := fun i =>
  if i = 2 then hole (.inl 1) else hole (.inl 0)

example : testWith everyone both (reads anyName denied) (embed C) simultaneous = false := by decide
example : testWith everyone both (reads anyName denied) (embed C)
    (fun _ => hole (.inl 0)) = true := by decide

/-- Round 40's two parameter roles. The late port in the equation is
    its own legal partner only when it too is designated. -/
abbrev ports : Mask 3 := fun i => i ≠ 1
abbrev key : Mask 3 := fun i => i = 0

def port : System rank 3 := [⟨hole 2,hole 0⟩]

example : escape U key (reflexive U) .weak (embed port) = false := by decide
example : escape U ports (reflexive U) .both (embed port) = true := by decide
example : (find U ports (reads nothing denied) [] base (embed port)).isSome := by decide

/-- The two atoms from Round 19. The very same private variable may
    be identified with the final input only in the trailing game. -/
def pair : Matrix rank 3 Unit :=
  [⟨hole (.inl 2),hole (.inr ())⟩,⟨hole (.inl 0),node true (fun _ => hole (.inr ()))⟩]

example : checkTail U key pair key (reflexive U) .both [()] (fun _ => [])
    (fun _ => Separation.goal rank true) [()] base := by decide

example : (find U key (reads anyName everyone) [()] base pair).isSome = false := by decide

example : (tailOne U key [false,true] base [] (Separation.goal rank true)).isSome := by decide

example : ¬ HasLead U key (reflexive U) key .both (fun _ : Unit => [])
    (fun _ => Separation.goal rank true) anyName everyone :=
  Separation.no true sig (by decide) .both anyName everyone

/-- One universal designated variable separates reflexive and strict escape
    under both trailing and leading validity (`OrderSeparation`). -/
example : (tailOne OrderSeparation.U OrderSeparation.K [false,true] base []
    (OrderSeparation.goal base)).isSome := by decide

example : escape OrderSeparation.U OrderSeparation.K
    (reflexive OrderSeparation.U) .both (embed (OrderSeparation.goal base)) = true := by decide

example : escape OrderSeparation.U OrderSeparation.K
    (strict OrderSeparation.U) .weak (embed (OrderSeparation.goal base)) = false := by decide

example : ¬ HasTail OrderSeparation.U OrderSeparation.K (strict OrderSeparation.U)
    OrderSeparation.K .weak (fun _ : Unit => []) (fun _ => OrderSeparation.goal base) :=
  (OrderSeparation.strict_vs_reflexive sig .weak (fun _ _ => True) (fun _ => True)).2.2.1

end JCA.Designated.Controls
