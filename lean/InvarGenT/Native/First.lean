import InvarGenT.Native.Loading

namespace InvarGenT.Native
open Runtime
variable {V : Type} {heap : Heap V} {calls : Calls V} {w : Nat}
  {ρ δ η : Store V} {e f g : Expr}

/-- An overflow witness stops at the offending operation, after exact
    operand evaluations. It need not allocate an out-of-range integer. -/
def Clear (w : Nat) (heap : Heap V) (calls : Calls V) (ρ : Store V) (e : Expr) :=
  ∀ δ f, Path ⟨w,false⟩ heap calls ρ e δ f → ¬ Overflow ⟨w,false⟩ heap calls δ f

theorem Path.append {s : Config} (a : Path s heap calls ρ e δ f) (b : Path s heap calls δ f η g) :
    Path s heap calls ρ e η g := by
  induction b with
  | here => exact a
  | next _ step ih => exact .next ih step

theorem Clear.tail (no : Clear w heap calls ρ e) (step : Step ⟨w,false⟩ heap calls ρ e δ f) :
    Clear w heap calls δ f :=
  fun _ _ path => no _ _ ((Path.next .here step).append path)

theorem Clear.child (no : Clear w heap calls ρ e) (d : Direct e f) :
    Clear w heap calls ρ f := no.tail (.direct d)

/-- If every visit along an exact prefix can perform its next operation
    exactly, a native execution has an exact replay. No typing hypothesis
    is needed for this direction. -/
theorem Run.prefix {v} (run : Run ⟨w,true⟩ heap calls ρ e v) (no : Clear w heap calls ρ e) :
    Run ⟨w,false⟩ heap calls ρ e v := by
  induction run with
  | var x => exact .var x
  | lit h => exact .lit h
  | add _ _ hl hr _ hv l r =>
    have el := l (no.child .addLeft)
    have er := r (no.child .addRight)
    exact .add el er hl hr (.inr (Classical.byContradiction
      (fun bad => no _ _ .here (.add el er hl hr bad)))) hv
  | scale _ h _ hv ih =>
    have ea := ih (no.child .scale)
    exact .scale ea h (.inr (Classical.byContradiction
      (fun bad => no _ _ .here (.scale ea h bad)))) hv
  | block _ h ih => exact .block (fun i => ih i (no.child (.field i))) h
  | closure h => exact .closure h
  | call _ _ h step f a => exact .call (f (no.child .fn)) (a (no.child .arg)) h step
  | apply i _ _ h matched _ _ tests _ f a l r body =>
    have ef := f (no.child .fn)
    have ea := a (no.child .arg)
    have left := fun j => l j (no.tail (.arm i ef ea h matched (.inl ⟨j,.inl rfl⟩)))
    have right := fun j => r j (no.tail (.arm i ef ea h matched (.inl ⟨j,.inr rfl⟩)))
    refine .apply i ef ea h matched left right tests (body (no.tail ?_))
    exact .arm i ef ea h matched (.inr ⟨rfl,fun j => ⟨_,_,_,_,left j,right j,tests j⟩⟩)
  | assertLe _ _ h k le _ l r b =>
    exact .assertLe (l (no.child .leLeft)) (r (no.child .leRight)) h k le (b (no.child .leBody))
  | assertEq _ _ _ l r b =>
    exact .assertEq (l (no.child .eqLeft)) (r (no.child .eqRight)) (b (no.child .eqBody))
  | letIn _ matched _ i j =>
    have rhs := i (no.child .rhs)
    exact .letIn rhs matched (j (no.tail (.opening rhs matched)))
  | letRec b _ ih => exact .letRec b (ih (no.tail (.recBody b)))

theorem Step.prefix (step : Step ⟨w,true⟩ heap calls ρ e δ f) (no : Clear w heap calls ρ e) :
    Step ⟨w,false⟩ heap calls ρ e δ f := by
  cases step with
  | direct d => exact .direct d
  | opening rhs matched => exact .opening (rhs.prefix (no.child .rhs)) matched
  | recBody b => exact .recBody b
  | arm i ef ea h matched visit =>
    have fn := ef.prefix (no.child .fn)
    have arg := ea.prefix (no.child .arg)
    apply Step.arm i fn arg h matched
    rcases visit with guard | ⟨rfl,passed⟩
    · exact .inl guard
    · refine .inr ⟨rfl,fun j => ?_⟩
      obtain ⟨_,_,_,_,l,r,ok⟩ := passed j
      exact ⟨_,_,_,_,l.prefix (no.tail (.arm i fn arg h matched (.inl ⟨j,.inl rfl⟩))),
        r.prefix (no.tail (.arm i fn arg h matched (.inl ⟨j,.inr rfl⟩))),ok⟩

theorem Path.prefix (path : Path ⟨w,true⟩ heap calls ρ e δ f) (no : Clear w heap calls ρ e) :
    Path ⟨w,false⟩ heap calls ρ e δ f ∧ Clear w heap calls δ f := by
  induction path with
  | here => exact ⟨.here,no⟩
  | next _ step ih =>
    have one := step.prefix ih.2
    exact ⟨.next ih.1 one,ih.2.tail one⟩

theorem Bad.prefix {ext inv} (bad : Bad ⟨w,true⟩ ext inv heap calls ρ e)
    (no : Clear w heap calls ρ e) : Bad ⟨w,false⟩ ext inv heap calls ρ e := by
  cases bad with
  | reject => exact .reject
  | assertion l r h k fail =>
    exact .assertion (l.prefix (no.child .leLeft)) (r.prefix (no.child .leRight)) h k fail
  | primitive f a h fail =>
    exact .primitive (f.prefix (no.child .fn)) (a.prefix (no.child .arg)) h fail

end InvarGenT.Native

namespace InvarGenT.Native
open Runtime Formula
variable {V : Type} {heap : Heap V} {calls : Calls V} {w : Nat}
  {foreign : Name → V} {ρ δ η : Store V} {e f : Expr} {program : List Item}

def NoOverflow (w : Nat) (heap : Heap V) (calls : Calls V) (foreign : Name → V)
    (ρ : Store V) (program : List Item) :=
  ∀ δ e, Start ⟨w,false⟩ heap calls foreign ρ program δ e → Clear w heap calls δ e

theorem Start.prefix (focus : Start ⟨w,true⟩ heap calls foreign ρ program δ e)
    (no : NoOverflow w heap calls foreign ρ program) :
    Start ⟨w,false⟩ heap calls foreign ρ program δ e := by
  induction focus with
  | definition => exact .definition
  | test built mem => exact .test built mem
  | @later ρ δ i _ _ _ step _ ih =>
    have good : Load ⟨w,false⟩ heap calls foreign ρ i δ := by
      cases step with
      | prim => exact .prim
      | recursive b => exact .recursive b
      | define run m => exact .define (run.prefix (no _ _ .definition)) m
    exact .later good (ih (fun _ _ reached => no _ _ (.later good reached)))

/-- If a checked source program can fail on signed arithmetic, an
    overflow can already be visited along an exact prefix. It may be
    in a preceding top-level definition. -/
theorem failure_requires_overflow {ext : External} {check : Prop → Formula → Prop}
    (trust : Reliable check) {declared : Ctor → Prop} {facts : Nat → Invariant} {r : Nat}
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (prims : Contract (facts r) ext heap calls) {Γ}
    (supplied : ∀ i ∈ program, Supplies (facts r) ext heap foreign i)
    (env : Models (Has (facts r) ext heap) ρ Γ)
    (ok : Checked check (facts r) Γ program)
    (focus : Start ⟨w,true⟩ heap calls foreign ρ program δ e)
    (path : Path ⟨w,true⟩ heap calls δ e η f)
    (bad : Bad ⟨w,true⟩ ext (facts r) heap calls η f) :
    ∃ δ' e' η' g, Start ⟨w,false⟩ heap calls foreign ρ program δ' e' ∧
      Path ⟨w,false⟩ heap calls δ' e' η' g ∧ Overflow ⟨w,false⟩ heap calls η' g := by
  apply Classical.byContradiction
  intro none
  have no : NoOverflow w heap calls foreign ρ program :=
    fun _ _ start _ _ atOp overflow => none ⟨_,_,_,_,start,atOp,overflow⟩
  have start := focus.prefix no
  obtain ⟨exactPath,noHere⟩ := path.prefix (no _ _ start)
  exact exact_prefix trust coverage rounds prims supplied env ok start exactPath (bad.prefix noHere)

end InvarGenT.Native
