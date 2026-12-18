import JCA.Designated.BinaryTracks
import JCA.Designated.Source
import JCA.Repeated.Turing

namespace JCA.Designated.Tracks
open JCA.Binary (Cover)
open Forbidden Branching

variable {S X Z : Type} {r : S → Nat} {k : Z → Nat} (P : Padding k)
    (root : Tree r) (rules : List (Tree r × Tree r)) (s : Cover S) (v : Cover X)
    (u t : Pattern r X)

noncomputable def codes : Binary.Table (table root (system rules)) (Option X) :=
  ⟨uniqueCover (markers root rules s v),uniqueCover (ordinary s (labels v))⟩

noncomputable def problem :=
  translate (translate (questions (markers root rules s v) v root u t)
    (Binary.frame (codes root rules s v))) P.pad

theorem stageB (rigid : Bool) (K priv : Mask (size (dim v) (width (markers root rules s v))))
    (mode : Rule) (subset : ∀ i, K i → T (dim v) (width (markers root rules s v)) i) :
    Instance P (problem P root rules s v u t) rigid K priv mode
      (Forbidden.read (dim v) (width (markers root rules s v))) ↔
      TwoCalls root (system rules) u t := by
  rw [guarded_iff _ _ _ _ _ _ subset,problem,retract _ P.pad P.unpad P.roundtrip,
    Binary.binary_iff,native_iff]

open Repeated.History (Diagram)

variable {G : Type} {L : JCA.Binary.Layout (G ⊕ Unit)} {n : Nat}

/-- Dimensions depend on the indexed system alone. Both prefixes use
    the same matrices, built from the actual source patterns. -/
def Boundary (R : Repeated.Rules L n) (start goal : JCA.Binary.Source L (Fin 6))
    (verdict : Prop) :=
  let v := finCover 6
  let s := Repeated.Indexed.Source.alphabet L
  let root := Repeated.Rules.close R.base
  let d := dim v
  let p := width (markers root R.directedRules s v)
  let F := problem P root R.directedRules s v start goal
  ∀ (rigid : Bool) (K priv : Mask (size d p)) (mode : Rule),
    (∀ i, K i → T d p i) →
    (HasLead (U d p rigid) K (comparison d p rigid) (T d p) mode
      (fun _ : Unit => premise P F) (fun _ => conclusion P F) (Forbidden.read d p) priv ↔ verdict)

theorem boundary (R : Repeated.Rules L n) (start goal : JCA.Binary.Source L (Fin 6))
    {verdict : Prop} (source : (∃ d, R.Steps (JCA.Binary.fill d start) (JCA.Binary.fill d goal)) ↔ verdict) :
    Boundary P R start goal verdict := by
  intro rigid K priv mode subset
  exact (stageB P (Repeated.Rules.close R.base) R.directedRules (Repeated.Indexed.Source.alphabet L)
    (finCover 6) start goal rigid K priv mode subset).trans
      ((Repeated.Indexed.Source.two_calls R start goal).trans source)

theorem indexed {accepts : X → Prop} (source : Repeated.Indexed.Source accepts) :
    ∃ G : Type, ∃ L : JCA.Binary.Layout (G ⊕ Unit), ∃ n, ∃ R : Repeated.Rules L n,
      ∃ start : X → JCA.Binary.Source L (Fin 6), ∃ goal : JCA.Binary.Source L (Fin 6),
      ∀ x, ((∃ d, R.Steps (JCA.Binary.fill d (start x)) (JCA.Binary.fill d goal)) ↔ accepts x) ∧
        Boundary P R (start x) goal (accepts x) := by
  obtain ⟨G,L,n,R,start,goal,eq⟩ := source
  exact ⟨G,L,n,R,start,goal,fun x => ⟨eq x,boundary P R _ _ (eq x)⟩⟩

theorem diagram {A B U : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U]
    (D : Diagram A B U) (a : Cover A) (b : Cover B) (u : Cover U)
    (base : A) (input : Repeated.History.T B) {verdict : Prop} (ok : D.Shift input ↔ verdict) :
    Boundary P (D.system a b u) (Diagram.first input) D.second verdict :=
  boundary P _ _ _ ((Iff.symm (exists_congr (fun _ => Repeated.Rules.reach_iff))).trans
    ((D.source a b u base input).trans ok))

open Repeated.Stacks

theorem universal (x : Repeated.Universal.Instance) :
    Boundary P (Repeated.Interpreter.E.diagram.system
      (glyphs Repeated.Interpreter.controls Repeated.Interpreter.symbols)
      (Repeated.Stacks.letters Repeated.Interpreter.controls Repeated.Interpreter.symbols)
      (states Repeated.Interpreter.controls Repeated.Interpreter.symbols))
      (Diagram.first (Repeated.Universal.start x)) Repeated.Interpreter.E.diagram.second
      (Repeated.Universal.accepts x) :=
  diagram P Repeated.Interpreter.E.diagram
    (glyphs Repeated.Interpreter.controls Repeated.Interpreter.symbols)
    (Repeated.Stacks.letters Repeated.Interpreter.controls Repeated.Interpreter.symbols)
    (states Repeated.Interpreter.controls Repeated.Interpreter.symbols)
    .last (Repeated.Universal.start x) (Repeated.Interpreter.fixed_shift x.1 x.2)

theorem halting {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A) (input : List A) :
    let D := (Repeated.TapeMachine.engine M).diagram
    Boundary P (D.system (Repeated.TapeMachine.moves qs as) (Repeated.TapeMachine.views qs as)
      (Repeated.TapeMachine.checks qs as))
      (Diagram.first (Repeated.TapeMachine.start M input)) D.second (M.Halts input) :=
  diagram P (Repeated.TapeMachine.engine M).diagram (Repeated.TapeMachine.moves qs as)
    (Repeated.TapeMachine.views qs as) (Repeated.TapeMachine.checks qs as)
    .last (Repeated.TapeMachine.start M input) (Repeated.TapeMachine.shift M input)

end JCA.Designated.Tracks
