import InvarGenT.Progress.Diagnose
import InvarGenT.Progress.Replay

namespace InvarGenT.Progress.Screen
open Indexed View Runtime

inductive Verdict where
  | covered
  | missed (d : Decl) (ρ : Val)
  | unknown

def scalarField : TypeExpr → Bool
  | .int _ => true
  | _ => false

def field (ρ : Val) : TypeExpr → Int
  | .int n => val ρ n
  | _ => 0

def fields (d : Decl) (ρ : Val) := List.ofFn fun i => field ρ (d.field i)

def sample {V} (M : Machine V) (d : Decl) (ρ : Val) :=
  M.block d.ctor fun i => M.integer (field ρ (d.field i))

namespace Cases
variable (c : Cases) (ds : List Decl) (labels : List Nat) (tag : Nat)

def concrete (d : Decl) := c.understood d && everyArm fun i => scalarField (d.field i)

/-- A conservative warning is reported as unknown unless we can
    construct the missed input using just integers and one block. -/
def verdict : Verdict :=
  if c.family ds labels tag then .covered
  else match c.counter ds labels tag with
    | some (d,ρ) => if c.concrete d then .missed d ρ else .unknown
    | none => .unknown

variable {c ds labels tag}

theorem covered_iff : c.verdict ds labels tag = .covered ↔ c.family ds labels tag := by
  unfold verdict
  split
  · simp_all
  · split <;> (try split) <;> simp_all

theorem conclusive
    (all : ∀ d ∈ ds, d.tag = tag → c.concrete d ∧
      Linear.Presburger.supported (goal (premise labels d) (c.rows (.block d)))) :
    c.verdict ds labels tag ≠ .unknown := by
  unfold verdict
  split
  · nofun
  rename_i no
  split
  · rename_i d ρ found
    have h := counter_spec found
    rw [if_pos (all d h.1 h.2.1).1]
    nofun
  · rename_i eq
    exact (no ((counter_iff fun d m h => (all d m h).2).mp eq)).elim

theorem not_accepted {d ρ} (witness : c.verdict ds labels tag = .missed d ρ) :
    d ∈ ds ∧ d.tag = tag ∧ allHold ρ d.guard ∧ c.concrete d ∧
      ¬ c.matrix.accepts (sketch d ρ) := by
  unfold verdict at witness
  split at witness
  · contradiction
  split at witness
  · rename_i e τ h
    split at witness
    · rename_i yes
      cases witness
      obtain ⟨m,eq,guard,no⟩ := counter_spec h
      exact ⟨m,eq,((all_append ..).mp guard).1,yes,
        fun ok => no (recover_row (identified ((Bool.and_eq_true ..).mp yes).1) ok)⟩
    · contradiction
  · contradiction

theorem witnessed {V} {M : Machine V} {s : Scope} (mem : M.Storage s)
    (reg : ∀ d ∈ ds, s.ctor d.ctor) {d ρ}
    (witness : c.verdict ds labels tag = .missed d ρ)
    (mode : Mode) (inv : Invariant) (ext : External) :
    HasAt mode inv ext M.heap (sample M d ρ) (.data tag [] [val ρ d.result]) ∧
      (∀ δ, c.matrix.stuck M.heap M.calls δ (sample M d ρ)) ∧
      ∀ fn saved e, M.heap fn = .closure saved
          (.abs c.matrix.p c.matrix.m c.matrix.l c.matrix.r e) →
        ∀ k ≥ c.matrix.cost, M.dispatch (M.run k) fn (sample M d ρ) = .unmatched := by
  obtain ⟨member,rfl,guard,ok,no⟩ := not_accepted witness
  obtain ⟨understood,ints⟩ := (Bool.and_eq_true ..).mp ok
  have known := reg d member
  have typed (i : Fin d.arity) : HasAt mode inv ext M.heap (M.integer (field ρ (d.field i)))
      ((d.field i).eval ρ) := by
    have hit := every_iff.mp ints i
    generalize d.field i = t at hit ⊢
    cases t <;> try contradiction
    apply HasAt.close
    rw [mem.integer]
    exact .integer _
  have seen := mem.block d.ctor (fun i => M.integer (field ρ (d.field i))) known
  have root : HasAt mode inv ext M.heap (sample M d ρ) (d.ctor.result (val ρ d.result)) := by
    apply HasAt.close
    rw [sample,seen]
    exact .block _ ρ ⟨rfl,guard⟩ typed
  have legal : Legal s.ctor (Live (HasAt mode inv ext M.heap)) 1
      (d.ctor.result (val ρ d.result)) (sketch d ρ) :=
    .block _ ρ known ⟨rfl,guard⟩ fun i => .stop ⟨_,typed i⟩
  have obs : Describes M.heap (HasAt mode inv ext M.heap) (sample M d ρ) (sketch d ρ) :=
    .block root seen fun i => .leaf (typed i)
  exact ⟨root,Matrix.blocked mem c.depth legal obs (numeric understood) no,
    fun _ _ _ atFn _ enough => Matrix.rejected mem c.depth legal obs (numeric understood) no
      atFn enough⟩

end Cases
end InvarGenT.Progress.Screen
