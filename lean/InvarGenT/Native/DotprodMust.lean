import InvarGenT.Native.DotprodReturn

namespace InvarGenT.Native.Dotprod.Machine
open Arrays Runtime

variable {w n m i : Nat} {ρ : Store Addr} {u v : Addr}

private theorem var_eq {x : Name} (h : Executes w n m ρ (.var x) v) : v = ρ x := by
  cases h
  rfl

private theorem lit_eq {z : Int} (h : Executes w n m ρ (.lit z) v) :
    heap w n m v = .integer z := by
  cases h with
  | lit e => exact e

/-- Two empty arrays may have the same representation. The length
    is determined even when the identifier is ambiguous. -/
private theorem partial_get (h3 : ρ 3 = .arr 1) (h4 : ρ 4 = .prim 1)
    (h : Executes w n m ρ (.app (.var 4) (.var 3)) v) :
    ∃ a, heap w n m v = .primitive (a+2) ∧ (table n m).len a = m := by
  cases h with
  | call ef ea eq call =>
    rw [var_eq ef,h4] at eq
    cases eq
    rw [var_eq ea,h3] at call
    cases call with
    | get arr ret =>
      exact ⟨_,ret,(congrArg Ctor.arity (Node.block.inj arr).1).symm⟩
  | apply _ ef _ eq =>
    rw [var_eq ef,h4] at eq
    cases eq

private theorem slot_bound (h3 : ρ 3 = .arr 1) (h4 : ρ 4 = .prim 1)
    (index : heap w n m (ρ 0) = .integer i) (h : Executes w n m ρ (read 3) v) : i < m := by
  cases h with
  | call ef ea eq call =>
    obtain ⟨a,fn,len⟩ := partial_get h3 h4 ef
    rw [fn] at eq
    cases eq
    cases call with
    | read j val =>
      rw [var_eq ea,index] at val
      have := Node.integer.inj val
      omega
  | apply _ ef _ eq =>
    obtain ⟨a,fn,_⟩ := partial_get h3 h4 ef
    rw [fn] at eq
    cases eq

private theorem one_more (rep : Fits w n) (le : i < n)
    (index : heap w n m (ρ 0) = .integer i)
    (h : Executes w n m ρ (.add (.var 0) (.lit 1)) v) :
    heap w n m v = .integer (i+1 : Nat) := by
  cases h with
  | add el er hl hr _ out =>
    rw [var_eq el,index] at hl
    rw [lit_eq er] at hr
    cases hl
    cases hr
    exact out.trans (congrArg Node.integer (wrap_iff.mpr (exact_nat rep le)))

/-- Three points in an iteration where a successful derivation must
    continue. The induction follows evaluations, without assuming a
    deterministic allocator or a priority order on matching arms. -/
private inductive Pending (w n m : Nat) : Store Addr → Expr → Prop where
  | entry {ρ a} (i : Nat) : i ≤ m →
      heap w n m (ρ 5) = .closure (saved n) loop →
      (∀ v, Executes w n m ρ a v → heap w n m v = .integer i) →
      Pending w n m ρ (.app (.var 5) a)
  | both {i : Nat} {v} : i ≤ m → heap w n m v = .integer i →
      Pending w n m ((saved n).extend [(0,v)]) step
  | right {i : Nat} {v} : i ≤ m → heap w n m v = .integer i →
      Pending w n m ((saved n).extend [(0,v)]) second

private theorem impossible {e : Expr} (rep : Fits w n) (shorter : m < n)
    (h : Executes w n m ρ e v) (pending : Pending w n m ρ e) : False := by
  induction h with
  | call ef _ eq =>
    cases pending with
    | entry _ _ code =>
      rw [var_eq ef,code] at eq
      cases eq
  | apply j ef ea eq matched leftRun rightRun guard _ _ _ _ _ ih =>
    cases pending with
    | entry i le code exactArg =>
      have index := exactArg _ ea
      rw [var_eq ef,code] at eq
      cases eq
      cases matched
      have alternatives : j = 0 ∨ j = 1 := by omega
      rcases alternatives with rfl | rfl
      · let z : Fin (count 0) := ⟨0,Nat.zero_lt_succ _⟩
        obtain ⟨hl,hr,go⟩ := guard z
        rw [var_eq (leftRun z)] at hl
        rw [var_eq (rightRun z)] at hr
        have l := Node.integer.inj (hl.symm.trans (stored (n := n) (m := m) rep))
        have r := Node.integer.inj (hr.symm.trans index)
        omega
      · exact ih (.both le index)
  | letIn readRun matched _ _ ih =>
    cases pending with
    | both le index =>
      cases matched
      exact ih (.right le index)
    | right le index =>
      have bound := slot_bound rfl rfl index readRun
      cases matched
      exact ih (.entry _ bound rfl (fun _ step => one_more rep (by omega) index step))
  | _ => cases pending

end InvarGenT.Native.Dotprod.Machine

namespace InvarGenT.Native.Dotprod.Machine
open Runtime Formula Controls

variable {w n m : Nat} {σ : Scheme} {v : Addr} {ρ : Store Addr}

private theorem allocated (b : Build (heap w n m) ρ loop v) :
    heap w n m v = .closure (saved n) loop := by
  cases b with
  | closure h => cases v <;> cases h; rfl

/-- Success forces the same cutoff, independently of the annotation.
    Thus a different allocation or choice of arms cannot turn a short
    right array into a successful run of the loop. -/
theorem returns_iff (rep : Fits w n) :
    (∃ v, Executes w n m entry (program σ) v) ↔ n ≤ m := by
  constructor
  · rintro ⟨v,h⟩
    apply Nat.le_of_not_gt
    intro bad
    cases h with
    | letIn _ _ recRun =>
      cases recRun with
      | letRec b init =>
        exact impossible rep bad init (.entry 0 (Nat.zero_le _) (allocated b)
          (fun _ run => lit_eq run))
  · exact fun order => ⟨_,returns rep order _⟩

theorem exact_precondition (rep : Fits w n) (A : Ty) (σ : Scheme) :
    ((∃ τ t, Accepted Valid (gen plain true (base A n m)
      ((Config.mk w true).shadow (program τ)) t)) ↔ n ≤ m) ∧
    (Safe w n m (progress n) ↔ n ≤ m) ∧
    ((∃ v, Executes w n m entry (program σ) v) ↔ n ≤ m) :=
  ⟨inference_iff rep, safe_iff rep, returns_iff rep⟩

end InvarGenT.Native.Dotprod.Machine
