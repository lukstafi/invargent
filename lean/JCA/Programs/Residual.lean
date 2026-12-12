import JCA.Branching.Frames
import JCA.Programs.Roster

namespace JCA.Programs
open Pattern Branching
variable {S T X : Type} {r : S → Nat} {k : T → Nat}

/-- A substitution that fixes a pattern fixes each of its variables. -/
theorem untouched {μ : X → Pattern r X} {t : Pattern r X} {x : X}
    (same : t.sub μ = t) (mem : occurs x t) : μ x = .hole x := by
  induction t with
  | hole y =>
    obtain rfl := (show x = y from mem)
    exact same
  | node g args ih =>
    obtain ⟨j,h⟩ := mem
    exact ih j (congrFun (eq_of_heq (Pattern.node.inj same).2) j) h

def restrict (p : X → Prop) (t : Pattern r X) (ok : ∀ x, occurs x t → p x) :
    Pattern r {x // p x} :=
  match t with
  | .hole x => .hole ⟨x, ok x rfl⟩
  | .node g args => .node g fun i => restrict p (args i) (fun x h => ok x ⟨i,h⟩)

theorem restrict_sub (p : X → Prop) (t : Pattern r X) (ok : ∀ x, occurs x t → p x) :
    (restrict p t ok).sub (fun x => hole x.val) = t := by
  induction t with
  | hole => rfl
  | node g args ih =>
    rw [restrict,sub]
    congr 1
    funext i
    exact ih i _

/-- A guided run fixes a particular idempotent unifier. Keeping just
    its residual names gives the exact arity of the field constructor. -/
structure Solved (D : Constraint r X) where
  ps : List (Pivot r X)
  run : Run D ps

namespace Solved

variable {D : Constraint r X}

noncomputable def ofHolds {θ : X → Tree r} (h : Holds D θ) : Solved D where
  ps := (guided D h _ (covered D)).choose
  run := (guided D h _ (covered D)).choose_spec.1

variable (U : Solved D)

noncomputable def μ := compose U.ps
def free (x : X) := U.μ x = .hole x
abbrev Name := {x // U.free x}

noncomputable def names (xs : Roster X) : Roster U.Name := xs.select U.free

noncomputable def rhs (x : X) : Pattern r U.Name :=
  restrict U.free (U.μ x) (fun _ h => untouched (U.run.mgu.idempotent x) h)

@[simp] theorem residual (x : U.Name) : U.rhs x.val = .hole x := by
  have h : U.μ x.val = .hole x.val := x.property
  have restrict_eq (t : Pattern r X) (w : ∀ y, occurs y t → U.free y)
      (e : t = hole x.val) : restrict U.free t w = hole x := by subst t; rfl
  exact restrict_eq _ _ h

theorem restore (x : X) : (U.rhs x).sub (fun y => hole y.val) = U.μ x :=
  restrict_sub _ _ _

variable (F : Frames r k)

noncomputable def read (b : U.Name → Tree k) (x : X) := (F.term (U.rhs x)).eval b

@[simp] theorem recovered (b : U.Name → Tree k) (i : U.Name) :
    U.read F b i.val = b i := by simp [read,Frames.term,eval]

theorem recover_all (keep : F.Keeps) {g : X → Tree k} (ok : Holds (F.translate D) g) :
    U.read F (fun i => g i.val) = g := by
  funext x
  have h := F.fixed keep U.run ok x
  change (F.term (U.μ x)).eval g = _ at h
  rw [← U.restore x, ← F.sub_term, eval_sub] at h
  exact h

theorem realizes (b : U.Name → Tree k) : Holds (F.translate D) (U.read F b) := by
  have eq (x) : (F.term (U.μ x)).eval (U.read F b) = U.read F b x := by
    rw [← U.restore x,← F.sub_term,eval_sub]
    simp [Frames.term,eval]
    rfl
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  have same := congrArg (fun t => (F.term t).eval (U.read F b)) (U.run.unifies a ha)
  change (F.term (a.lhs.sub U.μ)).eval _ = (F.term (a.rhs.sub U.μ)).eval _ at same
  rw [← F.sub_term, ← F.sub_term,eval_sub,eval_sub,funext eq] at same
  exact same

theorem instances (keep : F.Keeps) (g : X → Tree k) :
    Holds (F.translate D) g ↔ ∃ b, U.read F b = g := by
  constructor
  · exact fun ok => ⟨_,U.recover_all F keep ok⟩
  · rintro ⟨b,rfl⟩
    exact U.realizes F b

end Solved
end JCA.Programs
