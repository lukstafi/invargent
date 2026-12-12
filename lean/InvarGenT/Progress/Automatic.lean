import InvarGenT.Progress.Reflexive

namespace InvarGenT.Progress.Automatic
open Indexed Screen Inventory Runtime Symbolic

def Good (s : Scope) (x : Entry) := known s x ∧ ready s x

theorem supports {j : Job} (h : clean j.signature j.program) :
    ∀ x ∈ names j, Good (scope j.signature) x := by
  have prev : ∀ x ∈ expr j.program, known (scope j.signature) x := by
    intro x hx
    cases x <;> exact h.2 _ hx
  have body := admit h.1 prev
  rw [Screen.names,List.forall_mem_append]
  refine ⟨fun x hx => ⟨prev x hx,expr_ready body x hx⟩,fun _ h => ?_⟩
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨d,hd,rfl⟩,trivial⟩

theorem identifies {s : Scope} (sep : Separates s) {x y : Entry}
    (hx : Good s x) (hy : Good s y) (eq : matchesKey x y) : x = y := by
  cases x <;> cases y <;> try contradiction
  · exact congrArg Entry.block (sep hx.1 hy.1 (beq_iff_eq.mp eq))
  · exact congrArg Entry.fn (code_eq hx.2 hy.2 eq sep)

def index (j : Job) (x : Entry) := (names j).findIdx (matchesKey x)

theorem numbered {j : Job} (h : clean j.signature j.program) (reg : distinct j.signature) :
    Numbering (names j) (index j) := by
  intro x hx
  have lt : index j x < (names j).length :=
    List.findIdx_lt_length_of_exists ⟨x,hx,names_self j x hx⟩
  have eq := (List.findIdx_eq (p := matchesKey x) lt).mp rfl
  have all := supports h
  rw [List.getElem?_eq_getElem lt]
  exact congrArg some (identifies (separates reg) (all _ hx)
    (all _ (List.getElem_mem lt)) eq.1).symm

def dict (j : Job) := table (names j) (index j)
def engine (j : Job) := (dict j).machine noCalls

/-- A fully executable evaluator for the indexed job, including table
    construction. The same table allocates the caller's input blocks. -/
def execute (j : Job) (δ : Store Address) (d : Nat) := (engine j).run d δ j.program

variable {j : Job} {solve : Solver} {n : Nat}

theorem progress (trust : Trusted solve) (ok : accepts j solve n)
    (reg : distinct j.signature) :
    (dict j).Closed ∧ (∀ k, (dict j).scope.ctor k ↔ declared j.signature k) ∧
      ∀ δ, Models (Has (j.inv solve n) noExternals (dict j).heap) δ (global j.globals) →
        Answers j solve n (engine j) noExternals δ := by
  have checked := (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).1
  exact table_progress trust ok (numbered (registers_ok checked.1 checked.2) reg)

theorem closed (trust : Trusted solve) (ok : accepts j solve n)
    (reg : distinct j.signature) (localOnly : j.globals = []) :
    (∃ v, (∀ ρ, Has (j.inv solve n) noExternals (dict j).heap v (j.expected.eval ρ)) ∧
      ∃ b, ∀ d ≥ b, execute j blank d = .value v) ∨
      ((∀ d, execute j blank d = .cutoff) ∧ (engine j).Infinite blank j.program) := by
  have initial : Models (Has (j.inv solve n) noExternals (dict j).heap) blank
      (global j.globals) := by
    rw [localOnly]
    exact fun _ _ h => h.elim
  rcases (progress trust ok reg).2.2 _ initial with ⟨v,_,h,rest⟩|loop
  · exact .inl ⟨v,h,rest⟩
  · exact .inr ⟨loop.running,loop⟩

end InvarGenT.Progress.Automatic
