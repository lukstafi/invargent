import InvarGenT.Native.First

namespace InvarGenT.Native
open Runtime
variable {V : Type} {heap : Heap V} {calls : Calls V} {w : Nat}
  {foreign : Name → V} {ρ δ : Store V} {e f : Expr} {program : List Item}

theorem Run.native {v} (run : Run ⟨w,false⟩ heap calls ρ e v) :
    Run ⟨w,true⟩ heap calls ρ e v := by
  induction run with
  | var x => exact .var x
  | lit h => exact .lit h
  | add _ _ l r _ h il ir => exact .add il ir l r (.inl rfl) h
  | scale _ m _ h ih => exact .scale ih m (.inl rfl) h
  | block _ h ih => exact .block ih h
  | closure h => exact .closure h
  | call _ _ h k il ir => exact .call il ir h k
  | apply i _ _ h m _ _ g _ f a l r b => exact .apply i f a h m l r g b
  | assertLe _ _ h k le _ l r b => exact .assertLe l r h k le b
  | assertEq _ _ _ l r b => exact .assertEq l r b
  | letIn _ m _ l r => exact .letIn l m r
  | letRec b _ ih => exact .letRec b ih

theorem Step.native (step : Step ⟨w,false⟩ heap calls ρ e δ f) :
    Step ⟨w,true⟩ heap calls ρ e δ f := by
  cases step with
  | direct d => exact .direct d
  | opening run m => exact .opening run.native m
  | recBody b => exact .recBody b
  | arm i ef ea h m visit =>
    apply Step.arm i ef.native ea.native h m
    rcases visit with guard | ⟨rfl,passed⟩
    · exact .inl guard
    · refine .inr ⟨rfl,fun j => ?_⟩
      obtain ⟨_,_,_,_,l,r,ok⟩ := passed j
      exact ⟨_,_,_,_,l.native,r.native,ok⟩

theorem Path.native (path : Path ⟨w,false⟩ heap calls ρ e δ f) :
    Path ⟨w,true⟩ heap calls ρ e δ f := by
  induction path with
  | here => exact .here
  | next _ step ih => exact .next ih step.native

theorem Start.native (focus : Start ⟨w,false⟩ heap calls foreign ρ program δ e) :
    Start ⟨w,true⟩ heap calls foreign ρ program δ e := by
  induction focus with
  | definition => exact .definition
  | test b h => exact .test b h
  | later step _ ih =>
    cases step with
    | prim => exact .later .prim ih
    | recursive b => exact .later (.recursive b) ih
    | define run m => exact .later (.define run.native m) ih

theorem Overflow.native (bad : Overflow ⟨w,false⟩ heap calls ρ e) :
    Overflow ⟨w,true⟩ heap calls ρ e := by
  cases bad with
  | add l r hl hr bad => exact .add l.native r.native hl hr bad
  | scale l hl bad => exact .scale l.native hl bad

/-- Inspecting just exact prefixes finds an overflow if and only if
    one can be visited in the full native semantics. A later overflow
    may itself require earlier wrapping. -/
theorem criterion :
    NoOverflow w heap calls foreign ρ program ↔
      ∀ δ e η f, Start ⟨w,true⟩ heap calls foreign ρ program δ e →
        Path ⟨w,true⟩ heap calls δ e η f → ¬ Overflow ⟨w,true⟩ heap calls η f := by
  constructor
  · intro no _ _ _ _ focus path fail
    have clear := (path.prefix (no _ _ (focus.prefix no))).2
    apply clear _ _ .here
    cases fail with
    | add l r hl hr bad =>
      exact .add (l.prefix (clear.child .addLeft)) (r.prefix (clear.child .addRight)) hl hr bad
    | scale l hl bad => exact .scale (l.prefix (clear.child .scale)) hl bad
  · intro no _ _ start _ _ path fail
    exact no _ _ _ _ start.native path.native fail.native

end InvarGenT.Native
