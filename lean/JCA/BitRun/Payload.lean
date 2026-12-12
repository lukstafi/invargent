import JCA.BitRun.Number

namespace JCA.BitRun
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

variable {V T : Type}

def Fits (P : V → Prop) (cs : Formula V) :=
  ∀ c ∈ cs, P c.1.1 ∧ P c.2.1.1 ∧ P c.2.2.1

theorem fits_append {P : V → Prop} {cs ds : Formula V}
    (l : Fits P cs) (r : Fits P ds) : Fits P (cs ++ ds) := List.forall_mem_append.mpr ⟨l,r⟩

theorem fits_map {P : T → Prop} {cs : Formula V} (f : V → T)
    (ok : Fits (fun x => P (f x)) cs) : Fits P (cs.map (rename f)) := by
  intro d m
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
  exact ok _ h

theorem fits_bits {P : V → Prop} {f : Nat → Formula V} (W : Nat)
    (ok : ∀ i, Fits P (f i)) : Fits P (perBit W f) := by
  intro c m
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
  exact ok i c h

theorem fits_pin {P : V → Prop} {x : V} {b} (h : P x) : Fits P (pin x b) := by
  simp [Fits,pin,List.forall_mem_cons,h,and_self]

theorem fits_gate {P : V → Prop} {x y z : V} {f}
    (a : P x) (b : P y) (c : P z) : Fits P (gate f x y z) := by
  simp [Fits,gate,List.forall_mem_cons,a,b,c,and_self]

theorem fits_equal {P : V → Prop} {x y : V} {l}
    (a : P l.1) (b : P x) (c : P y) : Fits P (equalIf l x y) := by
  simp [Fits,equalIf,List.forall_mem_cons,a,b,c,and_self]

theorem fits_stage {P : V → Prop} {x y c p g r z next : V}
    (hx : P x) (hy : P y) (hc : P c) (hp : P p) (hg : P g) (hr : P r)
    (hz : P z) (hn : P next) : Fits P (stage x y c p g r z next) := by
  unfold stage
  repeat' first | apply fits_append | apply fits_gate | assumption

theorem payload_le {q : Nat} {cs : Gates A X B} (ok : Fits (fun x => weight x ≤ q) cs) :
    payload cs ≤ (3 * q) * cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    obtain ⟨⟨a,b,e⟩,t⟩ := List.forall_mem_cons.mp ok
    specialize ih t
    change weight c.1.1 + (weight c.2.1.1 + (weight c.2.2.1 + payload cs)) ≤ _
    rw [List.length_cons,Nat.mul_succ]
    omega

def logic : Words.CNF B → Nat
  | [] => 0
  | c :: cs => (c.length + 1)^2 + logic cs

theorem step_names (c : List (B × Bool)) {n : Nat} (h : c.length ≤ n) :
    Fits (fun x => weight x ≤ n+1) (steps (A := A) (X := X) c) := by
  induction c with
  | nil => exact fits_pin (show 1 ≤ n+1 by omega)
  | cons l t ih =>
    rw [steps]
    have lt := Nat.le_of_succ_le h
    exact fits_append (fits_gate (Nat.succ_pos _) (Nat.succ_le_succ lt)
      (Nat.succ_le_succ h)) (ih lt)

theorem clause_payload (c : List (B × Bool)) :
    payload (requireClause (A := A) (X := X) c) ≤ 12 * (c.length + 1)^2 := by
  apply Nat.le_trans (payload_le (q := c.length+1)
    (fits_append (step_names c (Nat.le_refl _)) (fits_pin (Nat.le_refl _))))
  rw [List.length_append,steps_size,show (pin (Node.suffix (A := A) (X := X) c) true).length = 1
        from rfl]
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
    Nat.mul_left_comm c.length 4 c.length]
  omega

theorem logic_payload (cs : Words.CNF B) :
    payload (cs.flatMap (requireClause (A := A) (X := X))) ≤ 12 * logic cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [List.flatMap_cons,payload_append,logic,Nat.mul_add]
    exact Nat.add_le_add (clause_payload _) ih

end JCA.BitRun
