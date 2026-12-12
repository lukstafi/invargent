import InvarGenT.Native.Preservation
import InvarGenT.Native.Erase

namespace InvarGenT.Native
open Runtime
variable {V : Type} {heap : Heap V} {calls : Calls V} {s : Config}
  {inv : Invariant} {ext : External}

theorem direct_shadow {e f c Γ t} (d : Direct e f)
    (typed : Typed inv c Γ (s.shadow e) t) :
    ∃ u, Typed inv false Γ (s.shadow f) u := by
  cases d with
  | addLeft =>
    obtain ⟨_,_,_,_,l,_⟩ := Config.add_iff.mp typed
    exact ⟨_,l⟩
  | addRight =>
    obtain ⟨_,_,_,_,_,r⟩ := Config.add_iff.mp typed
    exact ⟨_,r⟩
  | scale =>
    obtain ⟨_,_,_,h⟩ := Config.scale_iff.mp typed
    exact ⟨_,h⟩
  | _ =>
    cases typed
    first | exact ⟨_, by assumption⟩ | exact ⟨_, by apply_assumption⟩

def Pass (s : Config) (heap : Heap V) (calls : Calls V) (ρ : Store V) (l r : Expr) :=
  ∃ u v m n, Run s heap calls ρ l u ∧ Run s heap calls ρ r v ∧
    heap u = .integer m ∧ heap v = .integer n ∧ m ≤ n

/-- Visits do not require the expression being entered to return. -/
inductive Step (s : Config) (heap : Heap V) (calls : Calls V) :
    Store V → Expr → Store V → Expr → Prop where
  | direct {ρ e f} : Direct e f → Step s heap calls ρ e ρ f
  | opening {ρ p rhs e v vs} :
      Run s heap calls ρ rhs v → Matches heap p v vs →
      Step s heap calls ρ (.letIn p rhs e) (ρ.extend vs) e
  | recBody {ρ x σ rhs e v} :
      Build heap (ρ.push x v) rhs v →
      Step s heap calls ρ (.letRec x σ rhs e) (ρ.push x v) e
  | arm {ρ f a fn arg saved n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr}
      (i : Fin n) {vs next} :
      Run s heap calls ρ f fn → Run s heap calls ρ a arg →
      heap fn = .closure saved (.abs p m l r e) → Matches heap (p i) arg vs →
      ((∃ j, next = l i j ∨ next = r i j) ∨
        (next = e i ∧ ∀ j, Pass s heap calls (saved.extend vs) (l i j) (r i j))) →
      Step s heap calls ρ (.app f a) (saved.extend vs) next

inductive Path (s : Config) (heap : Heap V) (calls : Calls V) (ρ : Store V) (e : Expr) :
    Store V → Expr → Prop where
  | here : Path s heap calls ρ e ρ e
  | next {δ f η g} : Path s heap calls ρ e δ f → Step s heap calls δ f η g →
      Path s heap calls ρ e η g

theorem Pass.replay {ρ l r c Γ m n}
    (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (env : Models (Has inv ext (s.view heap)) ρ Γ)
    (left : Typed inv c Γ (s.shadow l) (.int m))
    (right : Typed inv c Γ (s.shadow r) (.int n))
    (passed : Pass s heap calls ρ l r) :
    Passed heap calls ρ l r ∧ m ≤ n := by
  obtain ⟨_,_,_,_,el,er,hl,hr,le⟩ := passed
  obtain ⟨rl,vl⟩ := el.preserves accurate prims env left
  obtain ⟨rr,vr⟩ := er.preserves accurate prims env right
  refine ⟨⟨_,_,_,_,rl.clean,rr.clean,hl,hr,le⟩, ?_⟩
  rw [vl.read (s.integer hl),vr.read (s.integer hr)] at le
  exact le

theorem Step.replay {ρ e δ f} (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (step : Step s heap calls ρ e δ f) (start : Ready inv ext (s.view heap) ρ (s.shadow e)) :
    Visit heap calls ρ e δ f ∧ Ready inv ext (s.view heap) δ (s.shadow f) := by
  obtain ⟨_,_,_,env,typed⟩ := start
  cases step with
  | direct d =>
    obtain ⟨_,h⟩ := direct_shadow d typed
    exact ⟨.direct d,_,_,_,env,h⟩
  | opening run matched =>
    cases typed with
    | letIn h arm =>
      obtain ⟨eval,value⟩ := run.preserves accurate prims env h
      obtain ⟨_,inner,he⟩ := (s.matched matched).opening value accurate env arm
      exact ⟨.opening eval.clean matched,_,_,_,inner,he⟩
  | recBody built =>
    cases typed with
    | letRec safe defn _ he =>
      exact ⟨.recBody built,_,_,_,env.push (recursive_allocation env safe (s.build built) defn),he⟩
  | arm i ef ea eq matched next =>
    cases typed with
    | app hf ha =>
      obtain ⟨rf,vf⟩ := ef.preserves accurate prims env hf
      obtain ⟨ra,va⟩ := ea.preserves accurate prims env ha
      obtain ⟨_,_,inner,guarded⟩ :=
        vf.enter va accurate (s.closure eq) (s.matched matched)
      cases guarded with
      | guards _ _ l r go =>
        rcases next with ⟨j, rfl | rfl⟩ | ⟨rfl, passed⟩
        · exact ⟨.arm i rf.clean ra.clean eq matched (.inl ⟨j,.inl rfl⟩),_,_,_,inner,l j⟩
        · exact ⟨.arm i rf.clean ra.clean eq matched (.inl ⟨j,.inr rfl⟩),_,_,_,inner,r j⟩
        · have ok := fun j => (passed j).replay accurate prims inner (l j) (r j)
          exact ⟨.arm i rf.clean ra.clean eq matched (.inr ⟨rfl,fun j => (ok j).1⟩),
            _,_,_,inner,go (fun j => (ok j).2)⟩

theorem Path.replay {ρ e δ f} (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (path : Path s heap calls ρ e δ f) (start : Ready inv ext (s.view heap) ρ (s.shadow e)) :
    Reaches heap calls ρ e δ f ∧ Ready inv ext (s.view heap) δ (s.shadow f) := by
  induction path with
  | here => exact ⟨.here,start⟩
  | next _ step ih =>
    obtain ⟨one,ready⟩ := step.replay accurate prims ih.2
    exact ⟨.next ih.1 one,ready⟩

end InvarGenT.Native
