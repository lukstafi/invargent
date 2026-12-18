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

/-- Only the matrices vary with the source input. The same pair of
    matrices works for both prefixes, every designation and every rule. -/
def Boundary (k : Z → Nat) (accepts : X → Prop) :=
  ∃ d p : Nat, ∃ D C : X → System k (size d p),
    ∀ (x : X) (rigid : Bool) (K priv : Mask (size d p)) (mode : Rule),
      (∀ i, K i → T d p i) →
      (HasLead (U d p rigid) K (comparison d p rigid) (T d p) mode
        (fun _ : Unit => D x) (fun _ => C x) (Forbidden.read d p) priv ↔ accepts x)

include P
theorem boundary {accepts : X → Prop} (source : Repeated.Indexed.Source accepts) :
    Boundary k accepts := by
  obtain ⟨G,r,root,rules,s,start,goal,eq⟩ := Repeated.Indexed.Source.two_calls source
  let v := finCover 6
  let F := fun x => problem P root rules s v (start x) goal
  refine ⟨dim v,width (markers root rules s v),fun x => premise P (F x),
    fun x => conclusion P (F x),?_⟩
  intro x rigid K priv mode subset
  exact (stageB P root rules s v (start x) goal rigid K priv mode subset).trans (eq x)

theorem universal : Boundary k Repeated.Universal.accepts :=
  boundary P Repeated.Universal.source

theorem halting {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A) : Boundary k M.Halts :=
  boundary P (Repeated.TapeMachine.directed M qs as)

end JCA.Designated.Tracks
