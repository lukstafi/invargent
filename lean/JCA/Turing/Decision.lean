import JCA.Turing.Program

namespace JCA.Turing.Diagonal

/-- A Boolean answer is attached to each state. It is read only
    when the current state and scanned symbol have no instruction. -/
structure Decider where
  program : Program
  verdict : Q program.states → Bool

namespace Decider

variable (d : Decider)

abbrev Position := Point (Q d.program.states) (A d.program.extra)

inductive Returns (b : Bool) : d.Position → Prop
  | halt {x} : d.program.next x.state (x.tape x.head) = none →
      d.verdict x.state = b → Returns b x
  | step {x q a dir} : d.program.next x.state (x.tape x.head) = some (q,a,dir) →
      Returns b (x.move q a dir) → Returns b x

def Reports (w : List Bool) (b : Bool) :=
  d.Returns b (d.program.machine.input (d.program.word w))

theorem returns_iff (x : d.Position) : (∃ b, d.Returns b x) ↔ d.program.machine.Terminates x := by
  constructor
  · rintro ⟨b,r⟩
    induction r with
    | halt no => exact .halt no
    | step yes _ ih => exact .step yes ih
  · intro h
    induction h with
    | halt no => exact ⟨_,.halt no rfl⟩
    | step yes _ ih =>
      obtain ⟨b,r⟩ := ih
      exact ⟨_,.step yes r⟩

theorem accepts_iff (w : List Bool) :
    d.program.Accepts w ↔ ∃ b, d.Reports w b := (d.returns_iff _).symm

theorem unique {w : List Bool} {b c : Bool}
    (f : d.Reports w b) (g : d.Reports w c) : b = c := by
  suffices ∀ {x : d.Position}, d.Returns b x → d.Returns c x → b = c from this f g
  intro x r s
  induction r with
  | halt no u =>
    cases s with
    | halt _ v => exact u.symm.trans v
    | step yes => cases no.symm.trans yes
  | step yes _ ih =>
    cases s with
    | halt no => cases no.symm.trans yes
    | step yes' rest =>
      cases yes.symm.trans yes'
      exact ih rest

theorem false_iff {w : List Bool} (total : d.program.Accepts w) :
    d.Reports w false ↔ ¬ d.Reports w true := by
  constructor
  · intro f t
    cases d.unique f t
  · intro h
    obtain ⟨b,r⟩ := (d.accepts_iff w).mp total
    cases b
    · exact r
    · exact (h r).elim

/-- Follow all instructions. Replace an unselected halt with an idle
    self-loop. The resulting machine halts exactly at selected exits. -/
def select (b : Bool) : Program where
  states := d.program.states
  extra := d.program.extra
  initial := d.program.initial
  next q a := match d.program.next q a with
    | some t => some t
    | none => if d.verdict q = b then none else some (q,a,.stay)

theorem idle (x : d.Position) : x.move x.state (x.tape x.head) .stay = x := by
  obtain ⟨q,i,t⟩ := x
  simp [Point.move,Dir.shift]
  funext j
  split
  · next e => rw [e]
  · rfl

theorem select_iff (b : Bool) (w : List Bool) :
    (d.select b).Accepts w ↔ d.Reports w b := by
  suffices ∀ x : d.Position, (d.select b).machine.Terminates x ↔ d.Returns b x from this _
  intro x
  constructor
  · intro t
    induction t with
    | @halt x no =>
      simp only [Program.machine,select] at no
      split at no
      · contradiction
      · next h =>
        split at no
        · next v => exact .halt h v
        · contradiction
    | @step x q a dir yes _ ih =>
      simp only [Program.machine,select] at yes
      split at yes
      · next h => exact .step (h.trans yes) ih
      · split at yes
        · contradiction
        · cases yes
          rw [d.idle] at ih
          exact ih
  · intro r
    induction r with
    | halt no v => exact .halt (by simp [Program.machine,select,no,v])
    | @step x q a dir yes _ ih =>
      exact .step (q := q) (a := a) (d := dir) (by simp [Program.machine,select,yes]) ih

/-- On valid codes the combined preprocessing and decision must halt.
    A true verdict is equivalent to the answer for that instance.
    This condition says nothing about words that are not codes. -/
def Decides {I : Type u} (make : Program → I) (yes : I → Prop) :=
  ∀ p, d.program.Accepts p.encode ∧ (d.Reports p.encode true ↔ yes (make p))

end Decider
end JCA.Turing.Diagonal
