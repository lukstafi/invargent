import InvarGenT.Progress.Declared
import InvarGenT.Progress.Complete

namespace InvarGenT.Progress.Screen
open Indexed Runtime Inventory Symbolic

def registers (ds : List Decl) (defs : List Definition) (e : Code) :=
  defs.all (fun d => details ds d.body) && details ds e

theorem registers_ok {ds defs e} {solve : Solver} {n labels G t}
    (ok : validate solve n labels G defs e t) (reg : registers ds defs e) :
    clean ds (link defs e) := by
  induction defs generalizing G with
  | nil => exact details_ok _ ((Bool.and_eq_true ..).mp reg).2
  | cons d rest ih =>
    simp only [registers,List.all_cons,Bool.and_eq_true] at reg
    obtain ⟨check,tail⟩ := (Bool.and_eq_true ..).mp ok
    have ready : Structural d.body.erase := by
      have fn := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp check).1).1
      cases h : d.body <;> rw [h] at fn <;> first | contradiction | trivial
    have body := details_ok _ reg.1.1
    have rest' := ih tail ((Bool.and_eq_true ..).mpr ⟨reg.1.2,reg.2⟩)
    simp only [clean,link,Scope.admits,expr,List.forall_mem_append]
    exact ⟨⟨ready,body.1,rest'.1⟩,body.2,rest'.2⟩

variable (j : Job) (solve : Solver) (n : Nat)

/-- Typing, registration and coverage are independent checks. -/
def accepts : Bool :=
  j.check solve n && registers j.signature j.defs j.main && screen j solve n

def Answers {V} (M : Machine V) (ext : External) (δ : Store V) :=
  (∃ v, Eval M.heap M.calls δ j.program v ∧
    (∀ ρ, Has (j.inv solve n) ext M.heap v (j.expected.eval ρ)) ∧
    ∃ b, ∀ d ≥ b, M.run d δ j.program = .value v) ∨ M.Infinite δ j.program

variable {j solve n}

theorem runs {V : Type} {M : Machine V} {ext : External} {s : Scope} {δ : Store V}
    (trust : Trusted solve) (ok : j.check solve n) (total : screen j solve n)
    (mem : M.Storage s) (known : s.admits j.program)
    (reg : Covered M.heap (declared j.signature))
    (fn : ∀ v ρ e, M.heap v = .closure ρ e →
      Coverage.total ⟨declared j.signature,j.inv solve n⟩ e)
    (contract : Contract (j.inv solve n) ext M.heap M.calls)
    (available : ∀ x u a b, ext x a b → Has (j.inv solve n) ext M.heap u a →
      ∃ v, M.calls x u v)
    (start : Models (Has (j.inv solve n) ext M.heap) δ (global j.globals)) :
    Answers j solve n M ext δ := by
  have svc : M.Services .single (j.inv solve n) ext :=
    ⟨accurate trust n reg,contract,available⟩
  have valid : Coverage.Valid ⟨declared j.signature,j.inv solve n⟩
      (Has (j.inv solve n) ext M.heap) M.heap := ⟨reg,svc.accurate,fn⟩
  have ready : ReadyAt .single (j.inv solve n) ext M.heap δ j.program :=
    ⟨_,_,_,start,linked trust ok (fun _ => 0)⟩
  have covered := Coverage.exhaustive valid svc.accurate contract ready (screen_ok total)
  rcases Machine.dichotomy mem svc known ready covered with ⟨v,trace,stable⟩|loop
  · exact .inl ⟨v,trace,j.preserves trust ok reg contract start trace,stable⟩
  · exact .inr loop

def names (j : Job) :=
  expr j.program ++ j.signature.map fun d => Entry.block d.ctor

theorem closures {P : Coverage} (ok : P.total j.program) (idx : Entry → Nat)
    {v ρ e} (eq : (table (names j) idx).heap v = .closure ρ e) : P.total e := by
  unfold Table.heap at eq
  split at eq <;> try contradiction
  all_goals split at eq <;> try contradiction
  rename_i decoded
  cases eq
  simp only [table] at decoded
  split at decoded
  · rename_i found
    cases decoded
    rcases List.mem_append.mp (List.mem_of_getElem? found) with mem|extra
    · exact Coverage.expr_included ok _ mem
    · simp at extra
  · contradiction

theorem tables (source : clean j.signature j.program) {idx}
    (num : Numbering (names j) idx) :
    let t := table (names j) idx
    t.Closed ∧ t.scope.admits j.program ∧ (∀ k, t.scope.ctor k ↔ declared j.signature k) := by
  let t := table (names j) idx
  have known : t.scope.admits j.program :=
    admit source.1 fun x h => num.supports x (List.mem_append_left _ h)
  have cl : t.Closed := by
    apply num.closed
    rw [names,List.forall_mem_append]
    exact ⟨expr_ready known,fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; trivial⟩
  have dom (k) : t.scope.ctor k ↔ declared j.signature k := by
    constructor
    · intro inTable
      rcases List.mem_append.mp (table_member inTable) with inExpr|extra
      · exact source.2 _ inExpr
      · obtain ⟨d,hd,eq⟩ := List.mem_map.mp extra
        exact ⟨d,hd,Entry.block.inj eq⟩
    · rintro ⟨d,hd,rfl⟩
      exact num.supports (.block d.ctor) (List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩))
  exact ⟨cl,known,dom⟩

theorem table_progress (trust : Trusted solve) (ok : accepts j solve n)
    {idx} (num : Numbering (names j) idx) :
    let t := table (names j) idx
    t.Closed ∧ (∀ k, t.scope.ctor k ↔ declared j.signature k) ∧
      ∀ δ, Models (Has (j.inv solve n) noExternals t.heap) δ (global j.globals) →
        Answers j solve n (t.machine noCalls) noExternals δ := by
  simp only [accepts,Bool.and_eq_true] at ok
  have source := registers_ok ok.1.1 ok.1.2
  let t := table (names j) idx
  obtain ⟨cl,known,dom⟩ := tables source num
  refine ⟨cl,dom,fun δ start => runs trust ok.1.1 ok.2 (Table.storage t cl noCalls) known
    (fun _ k _ h => (dom k).mp (cl.covered _ _ _ h))
    (fun _ _ _ => closures (screen_ok ok.2) idx) ?_ ?_ start⟩
  · exact fun _ _ _ _ _ bad => bad.elim
  · exact fun _ _ _ _ bad => bad.elim

/-- A single table works for every well-typed input. It includes all
    constructors in the signature, including those absent from the client. -/
theorem progress (trust : Trusted solve) (ok : accepts j solve n) :
    ∃ t : Table, t.Closed ∧ (∀ k, t.scope.ctor k ↔ declared j.signature k) ∧
      ∀ δ, Models (Has (j.inv solve n) noExternals t.heap) δ (global j.globals) →
        Answers j solve n (t.machine noCalls) noExternals δ := by
  obtain ⟨idx,num⟩ := numbering (names j)
  exact ⟨_,table_progress trust ok num⟩

theorem closed (trust : Trusted solve) (ok : accepts j solve n) (localOnly : j.globals = []) :
    ∃ t : Table, t.Closed ∧ Answers j solve n (t.machine noCalls) noExternals blank := by
  obtain ⟨t,cl,_,h⟩ := progress trust ok
  refine ⟨t,cl,h blank ?_⟩
  rw [localOnly]
  exact fun _ _ h => h.elim

end InvarGenT.Progress.Screen
