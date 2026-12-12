import InvarGenT.Progress.Job
import InvarGenT.Progress.Append
import InvarGenT.Progress.Family

namespace InvarGenT.Progress.Missing
open Indexed Indexed.Append Runtime Screen

theorem append_ok (a b : Int) : accepts (job a b) Linear.solve 0 := by
  rw [accepts,any_client]
  change true && registers signature (job 0 0).defs (job 0 0).main &&
    screen (job 0 0) Linear.solve 0 = true
  decide

def rows : Cases :=
  ⟨(fun _ : Fin 1 => .unpack nil Fin.elim0),fun _ => 0,fun _ => Fin.elim0⟩

def partialFn : Code :=
  .abs rows.arms rows.m rows.guards (fun _ => .number (.lit 0))

def singleton : Code :=
  .construct cons [(2,num 0),(3,num 5)] fun i =>
    if i.val = 0 then .number (.lit 5) else .construct nil [] Fin.elim0

def test (ds : List Decl) : Job :=
  ⟨ds,[],[],.app (vector (num 1)) partialFn singleton,.int (num 0)⟩

/-- The client passes the typing checker. Its only pattern is Nil.
    Erasing Cons from the signature fools the coverage test alone. -/
theorem separates :
    (test signature).check Linear.solve 0 ∧
    registers signature [] (test signature).main ∧
    screen (test signature) Linear.solve 0 = false ∧
    (test [nil]).check Linear.solve 0 ∧
    screen (test [nil]) Linear.solve 0 ∧
    registers [nil] [] (test [nil]).main = false ∧
    accepts (test [nil]) Linear.solve 0 = false := by decide

def dictionary : Table := { Lists.dict with code := fun _ => 0, fnAt := fun _ => some partialFn.erase }

def engine := dictionary.machine noCalls

theorem ready : dictionary.scope.admits (test signature).program := by
  refine ⟨⟨rfl,fun _ => ⟨⟨rfl,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,trivial⟩⟩,rfl,fun i => ?_⟩
  simp only [singleton,Code.erase]
  split
  · trivial
  · exact ⟨rfl,fun i => Fin.elim0 i⟩

theorem closed : dictionary.Closed where
  blocks := Lists.closed.blocks
  functions := fun _ _ h => by cases h; exact ready.1

theorem actual (d : Nat) : engine.run (d+3) blank (test signature).program = .unmatched := rfl

theorem named : rows.Decides signature [0] 0 := by
  constructor
  · intro d hd _ i
    simp [signature] at hd
    rcases hd with rfl|rfl
    · exact fun _ => rfl
    · intro eq
      have : (0 : Nat) = 2 := congrArg Ctor.arity eq
      contradiction
  · intro d hd _
    simp [signature] at hd
    rcases hd with rfl|rfl <;> decide

theorem enough : Cases.Sufficient signature [0] 0
    (View.Live (Has (invariant [0]) noExternals Lists.machine.heap)) := by
  intro d hd _ ρ pre i
  simp [signature] at hd
  rcases hd with rfl|rfl
  · exact Fin.elim0 i
  · have ge : 0 ≤ ρ 2 := pre _ (.head _)
    change View.Live _ ((if i.val = 0 then TypeExpr.int h else vector k).eval ρ)
    split
    · refine ⟨Lists.machine.integer (ρ 3),Has.close ?_⟩
      rw [Lists.mem.integer]
      exact .integer _
    · have val := Lists.encode_typed (List.replicate (ρ 2).toNat 0)
      rw [listTy,List.length_replicate,Int.toNat_of_nonneg ge] at val
      exact ⟨_,val⟩

theorem any_environment :
    ∃ n v, Has (invariant [0]) noExternals Lists.machine.heap v (.data 0 [] [n]) ∧
      ∀ ρ, rows.matrix.stuck Lists.machine.heap Lists.machine.calls ρ v := by
  refine Cases.miss named Lists.mem ?_ enough ?_ (by decide)
  · funext c
    apply propext
    rw [Lists.known]
    simp [declared,signature,eq_comm]
  · exact fun _ _ _ _ _ _ j => Fin.elim0 j

end InvarGenT.Progress.Missing
