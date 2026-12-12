import InvarGenT.Native.Shape

namespace InvarGenT.Native.Config
open Runtime
variable {s : Config} {inv : Invariant} {Γ : Env} {c : Bool} {e : Expr} {t : Ty}

theorem erase (typed : Typed inv c Γ (s.shadow e) t) : Typed inv c Γ e t := by
  induction e generalizing Γ c t with
  | var | lit | reject => exact typed
  | add a b i j =>
    obtain ⟨_,_,rfl,_,l,r⟩ := add_iff.mp typed
    exact .add (i l) (j r)
  | scale k a i =>
    obtain ⟨_,rfl,_,l⟩ := scale_iff.mp typed
    exact .scale k (i l)
  | ctor k args ih =>
    cases typed with
    | ctor a b guard fields => exact .ctor a b guard (fun i => ih i (fields i))
  | app f a i j =>
    cases typed with
    | app hf ha => exact .app (i hf) (j ha)
  | abs p m l r b il ir ib =>
    cases typed with
    | abs arms =>
      apply Judgment.abs
      intro i
      cases arms i with
      | arm fit body =>
        refine .arm (by simpa using fit) ?_
        intro Δ bind facts
        cases body Δ bind facts with
        | guards a z left right go =>
          exact .guards a z (fun j => il i j (left j)) (fun j => ir i j (right j))
            (fun passed => ib i (go passed))
  | assertLe _ _ _ i j k =>
    cases typed with
    | assertLe l r le h => exact .assertLe (i l) (j r) le (k h)
  | assertEq _ _ _ i j k =>
    cases typed with
    | assertEq l r h => exact .assertEq (i l) (j r) (k h)
  | letIn _ _ _ i j =>
    cases typed with
    | letIn rhs arm =>
      cases arm with
      | arm fit body =>
        refine .letIn (i rhs) (.arm (by simpa using fit) ?_)
        intro Δ bind facts
        cases body Δ bind facts with
        | guards _ _ _ _ go =>
          exact .guards Fin.elim0 Fin.elim0 (fun x => Fin.elim0 x) (fun x => Fin.elim0 x)
            (fun _ => j (go (fun x => Fin.elim0 x)))
  | letRec _ _ _ _ i j =>
    cases typed with
    | letRec safe rhs sat h =>
      exact .letRec ((recursive_iff ..).mp safe) (fun u m => i (rhs u m)) sat (j h)

theorem item_erase {i : Item} (ok : Item.OK inv Γ (s.item i)) : Item.OK inv Γ i := by
  cases i with
  | prim => exact ok
  | define =>
    cases ok with
    | define safe sat fit typed pub =>
      exact .define ((generalizable_iff ..).mp safe) sat fit (fun u m => erase (typed u m)) pub
  | recursive =>
    cases ok with
    | recursive safe sat typed tests =>
      exact .recursive ((recursive_iff ..).mp safe) sat (fun u m => erase (typed u m))
        (fun _ m => erase (tests _ (List.mem_map_of_mem m)))

theorem program_erase {program : List Item}
    (ok : WellTyped inv Γ (program.map s.item)) : WellTyped inv Γ program := by
  induction program generalizing Γ with
  | nil => exact .nil _
  | cons i rest ih =>
    cases ok with
    | cons h t =>
      rw [item_env] at t
      exact .cons (item_erase h) (ih t)

variable {V : Type} {heap : Heap V} {ext : External}

private theorem frame_erase {R : Relation V} {u : Node V}
    (f : Frame inv ext R (s.node u) t) : Frame inv ext R u t := by
  cases u with
  | integer | boolean | block | primitive => exact f
  | closure ρ fn =>
    cases fn with
    | abs =>
      cases f with
      | closure env typed => exact .closure env (erase typed)
    | add | scale =>
      rw [node,shadow,check] at f
      split at f <;> cases f
    | _ => cases f

/-- Clients of an external primitive can use its ordinary domain,
    even when the argument contains a closure. -/
theorem value_erase {v : V} (h : Has inv ext (s.view heap) v t) : Has inv ext heap v t :=
  ⟨Has inv ext (s.view heap), fun _ _ good => frame_erase good.observe, h⟩

end InvarGenT.Native.Config
