import JCA.TwoRigid.Base

/- The only collapsing pairs are two identical ok markers on the
   left, and two check markers in the same copy on the right. -/
namespace JCA.TwoRigid.Spec
open Chains
variable {C S : Type} (P : Spec C S)

private def flags : List Bool := [false,true]

private theorem mem_flags (i : Bool) : i ∈ flags := by cases i <;> simp [flags]

def ports : List (Symbol C S) :=
  flags.flatMap fun i => P.machine.constants.items.flatMap fun c =>
    [.test i c, .emit i c, .plain false i c, .plain true i c]

theorem mem_test (i : Bool) (c : C) : .test i c ∈ P.ports :=
  List.mem_flatMap.mpr ⟨i,mem_flags _,List.mem_flatMap.mpr
    ⟨c,P.machine.constants.complete _,.head _⟩⟩

theorem mem_emit (b : Bool) (c : C) : .emit b c ∈ P.ports :=
  List.mem_flatMap.mpr ⟨b,mem_flags _,List.mem_flatMap.mpr
    ⟨c,P.machine.constants.complete _,.tail _ (.head _)⟩⟩

theorem mem_plain (b i : Bool) (c : C) : .plain b i c ∈ P.ports :=
  List.mem_flatMap.mpr ⟨i,mem_flags _,List.mem_flatMap.mpr
    ⟨c,P.machine.constants.complete _,by cases b <;> simp⟩⟩

def symbols : Binary.Cover (Symbol C S) where
  items := [.guard,.ok false false,.ok false true,.ok true false,.ok true true] ++
    P.ports ++ P.machine.constants.items.map .input ++
    (flags.flatMap fun b => P.machine.constants.items.map (.output b)) ++
    (flags.flatMap fun i => P.machine.states.items.map (.check i))
  complete := by
    intro a
    cases a with
    | ok b i => cases b <;> cases i <;> simp
    | _ =>
      simp [mem_flags,P.mem_test,P.mem_emit,P.mem_plain,
        P.machine.constants.complete,P.machine.states.complete]

def portRule (side : Bool) (a : Symbol C S) : Hyp (Symbol C S) :=
  (.leaf a,P.atom side a)

def okRule (b i : Bool) : Hyp (Symbol C S) :=
  (.fork (.leaf (.ok b i)) (.leaf (.ok b i)),.leaf (.ok b i))

def checkRule (i : Bool) (s t : S) : Hyp (Symbol C S) :=
  (.fork (.leaf (.check i s)) (.leaf (.check i t)),.leaf (.check i (P.machine.fork s t)))

def rules (side : Bool) : List (Hyp (Symbol C S)) :=
  P.ports.map (P.portRule side) ++
    if side then
      flags.flatMap fun i => P.machine.states.items.flatMap fun s =>
        P.machine.states.items.map (P.checkRule i s)
    else
      flags.flatMap fun b => flags.map (okRule b)

theorem rules_left (e : Hyp (Symbol C S)) :
    e ∈ P.rules false ↔
      (∃ a ∈ P.ports, P.portRule false a = e) ∨ ∃ b i, okRule b i = e := by
  simp [rules,mem_flags]

theorem rules_right (e : Hyp (Symbol C S)) :
    e ∈ P.rules true ↔
      (∃ a ∈ P.ports, P.portRule true a = e) ∨ ∃ i s t, P.checkRule i s t = e := by
  simp [rules,mem_flags,P.machine.states.complete]

/- Repetitions in either enumeration are included. The counts are
   independent of the sizes of the trees substituted by each view. -/
private theorem uniformLength {A B : Type} (xs : List A) (f : A → List B)
    (n : Nat) (same : ∀ a, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,same,Nat.succ_mul,Nat.add_comm]

theorem length_ports : P.ports.length = 8 * P.machine.constants.items.length := by
  rw [ports,uniformLength _ _ (P.machine.constants.items.length * 4)]
  · simp only [flags,List.length_cons,List.length_nil]
    omega
  · intro i
    exact uniformLength _ _ 4 fun _ => rfl

theorem length_symbols :
    P.symbols.items.length = 5 + 11 * P.machine.constants.items.length +
      2 * P.machine.states.items.length := by
  simp [symbols,flags,P.length_ports]
  omega

theorem length_rules_left :
    (P.rules false).length = 8 * P.machine.constants.items.length + 4 := by
  simp [rules,flags,P.length_ports]

theorem length_rules_right :
    (P.rules true).length = 8 * P.machine.constants.items.length +
      2 * P.machine.states.items.length ^ 2 := by
  rw [rules,if_pos rfl,List.length_append,List.length_map,P.length_ports,
    uniformLength _ _ (P.machine.states.items.length ^ 2)]
  · rfl
  · intro i
    rw [Nat.pow_two]
    exact uniformLength _ _ _ fun _ => List.length_map _

end JCA.TwoRigid.Spec
