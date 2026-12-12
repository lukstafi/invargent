import JCA.Tiling.Pointwise

namespace JCA.Tiling
open TwoObservations

def unsigned : Bits → Nat
  | [] => 0
  | false::p => 2 * unsigned p
  | true::p => 2 * unsigned p + 1

theorem inc_value (p : Bits) (lt : unsigned p + 1 < 2^p.length) :
    unsigned (inc p) = unsigned p + 1 := by
  induction p with
  | nil => contradiction
  | cons b p ih =>
    cases b
    · rfl
    · rw [List.length_cons,Nat.pow_succ,unsigned] at lt
      rw [inc,unsigned,ih (by omega),unsigned]
      omega

theorem address_value (n i : Nat) (lt : i < 2^n) : unsigned (address n i) = i := by
  induction i with
  | zero =>
    rw [address]
    clear lt
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,unsigned,ih]
  | succ i ih =>
    have prev := ih (by omega)
    rw [address,inc_value _ (by rw [prev,address_length]; exact lt),prev]

namespace Torus
variable {n m : Nat} {B X : Type} {D : Domino B m}

/-- A word fitting on row zero and at least one legal pair in each direction. -/
structure Rich (n : Nat) (D : Domino B m) : Prop where
  fits : m ≤ 2^n
  legal : ∀ v, ∃ x y, D.legal v x y

def free (n : Nat) (D : Domino B m) (base : B) : Boards n B := fun _ p =>
  if h : unsigned (p.take n) < m then D.word ⟨_,h⟩ else base

theorem honors (r : Rich n D) (base : B) (i : Fin m) :
    free n D base 0 (pin n i.val) = D.word i := by
  have lt := Nat.lt_of_lt_of_le i.isLt r.fits
  have take : (pin n i.val).take n = address n i.val := by
    unfold pin
    simp
  simp [free,take,address_value n i.val lt,i.isLt]

/-- In the second row alone, no inter-array map constrains the boards.
    They can be filled freely except for the pins. -/
theorem free_boards (r : Rich n D) (v : (net n D).Input → Term X)
    (right : (net n D).Premise true v) : ∃ t, (net n D).Holds (Fact n D) v t := by
  obtain ⟨base,_,_⟩ := r.legal false
  let s := screen n D (contents m (free n D base))
  have h : (net n D).Holds (Fact n D) ((net n D).view true) s :=
    (holds_iff n D _).mpr (glued_of_pins (honors r base))
  let o : (net n D).Output (net n D).Input := {
    check k _ := match k with
      | .target t => s t
      | _ => .atom
    transfer _ _ := .atom }
  refine ⟨(o.sub v).targets,?_⟩
  have eq : v = fun h => observe v ((net n D).view true h) :=
    funext (((net n D).premise_iff true v).mp right)
  have fact : (net n D).Holds (Fact n D) (fun h => observe v ((net n D).view true h))
      (o.sub v).targets := by
    intro p q mem
    rw [Net.observe_read,Net.observe_read]
    exact congrArg (observe v) (h p q mem)
  rw [← eq] at fact
  exact fact

theorem Rich.source (r : Rich n D) (s : Source n) : ∃ a, (net n D).allowed s a := by
  cases s with
  | rotation =>
    obtain ⟨x,y,_⟩ := r.legal false
    exact ⟨(x,y),trivial⟩
  | adjacent v c =>
    obtain ⟨x,y,h⟩ := r.legal v
    exact ⟨(x,y),h⟩

theorem Rich.sample (r : Rich n D) (k : Id (net n D)) : ∃ c, (net n D).permits k c := by
  cases k with
  | source s =>
    obtain ⟨a,ok⟩ := r.source s
    exact ⟨.source s a,rfl,ok⟩
  | target t =>
    obtain ⟨x,_,_⟩ := r.legal false
    exact ⟨.target ((net n D).alphabet t) x,rfl⟩
  | privateCopy e =>
    obtain ⟨a,ok⟩ := r.source ((net n D).source e)
    exact ⟨.privateCopy e a,rfl,ok⟩

variable {v : (net n D).Input → Term X}

theorem transfers_ok (r : Rich n D) (h : (net n D).Joint v) (e : Link n) (b : Bool) :
    v ((net n D).finalReg (.privateCopy e) false) =
      v ((net n D).finalReg ((net n D).dest e b) false) := by
  obtain ⟨a,ok⟩ := r.source ((net n D).source e)
  cases b with
  | false => exact h.copy e a ok
  | true =>
    cases e with
    | expand j =>
      exact h.expansion (.expand j) a ok a.1 a.2 rfl
        (show n+n = n+n-1+1 by have := j.isLt; omega)
    | project j b => exact h.projection (.project j b) a ok (select b a) rfl rfl
    | compare d c b =>
      exact h.projection (.compare d c b) a ok (select b a) rfl
        (show n+n-(c.path b).length = n+n-(c.path false).length by rw [c.length])

theorem tile_value (h : (net n D).Joint v) (t : Target n m) (x : B) :
    ((net n D).both v).targets t =
      grow (v (.raw (.target ((net n D).alphabet t) x))) ((net n D).targetDepth t) :=
  h.uniform (.target t) (.target ((net n D).alphabet t) x) rfl false

theorem child_value (h : (net n D).Joint v) (q : Request n m) (i : q.Index) (b : Bool) (x : B) :
    ((net n D).both v).targets (child q i b) =
      grow (v (.raw (.target q.board x))) (n+n-(i.val+1)) := by
  unfold child
  split <;> exact tile_value h _ x

theorem joint_facts (h : (net n D).Joint v) (x : B) :
    (net n D).Holds (Fact n D) v ((net n D).both v).targets := by
  let t := ((net n D).both v).targets
  intro p q fact
  cases fact with
  | halves j =>
    change t (.board j.succ) = .fork (t (.half j false)) (t (.half j true))
    unfold t
    rw [tile_value h _ x,tile_value h _ x,tile_value h _ x]
    change grow (v (.raw (.target j.succ x))) (n+n) = _
    exact congrArg (grow (v (.raw (.target j.succ x))))
      (show n+n = n+n-1+1 by have := j.isLt;omega)
  | start q =>
    change t (.cut q 0) = t (.board q.board)
    unfold t
    rw [tile_value h _ x,tile_value h _ x]
    rfl
  | split q i =>
    change t (.cut q i.castSucc) = .fork (t (child q i false)) (t (child q i true))
    unfold t
    rw [tile_value h _ x,child_value h _ _ _ x,child_value h _ _ _ x]
    have := q.bound
    exact congrArg (grow (v (.raw (.target q.board x))))
      (show n+n-i.val = n+n-(i.val+1)+1 by omega)
  | initial i =>
    change t (final (.letter i)) = v (.raw (.target 0 (D.word i)))
    unfold t
    rw [tile_value h _ (D.word i)]
    change grow (v (.raw (.target 0 (D.word i)))) (n+n-(pin n i.val).length) = _
    rw [pin_length,Nat.sub_self,grow]

/-- Every ground input admits suitable outputs under these assumptions,
    including on a domino instance with no possible tiling. -/
theorem feasible (r : Rich n D) (X : Type := Empty) : (net n D).Feasible (Fact n D) X := by
  obtain ⟨x,_,_⟩ := r.legal false
  exact Net.feasible_of_branches (free_boards r) (fun _ h =>
    Net.both_ok h r.sample (transfers_ok r h) (joint_facts h x))

end Torus
end JCA.Tiling

namespace JCA.Tiling
open Binary.Signature

variable {X S T' E C A B : Type} {N : Net S T' E C A B} {F : N.Facts}

def Sentence {d : Nat} (U : Fin d → Prop) (D Q : Bool → Constraint arity (Fin d)) :=
  ∀ x : Fin d → T, ∃ g : Fin d → T, (∀ i, U i → g i = x i) ∧
    ∀ row, Holds (D row) g → Holds (Q row) g

namespace Net.Index
variable (J : N.Index F)

def atOutput (o : N.Output Empty) : N.Out → Ground
  | (.inl k,j) => o.check k j
  | (.inr e,b) => o.transfer e b

def extend (x : J.V → T) (o : N.Output Empty) : J.V → T :=
  Fin.addCases (motive := fun _ => T) (fun i => x (Fin.castAdd _ i))
    (fun i => encode (atOutput o (J.outputs.items.get i)))

theorem keep (x : J.V → T) (o : N.Output Empty) (i : J.V) (h : J.U i) :
    J.extend x o i = x i := by
  let j : Fin J.inputs.items.length := ⟨i.val,h⟩
  have eq : i = Fin.castAdd J.outputs.items.length j := Fin.ext rfl
  rw [eq,extend,Fin.addCases_left]

theorem extended (x : J.V → T) (o : N.Output Empty) : J.result (J.extend x o) = o := by
  have h (k : N.Out) : decode (J.extend x o (J.output k)) = atOutput o k := by
    rw [extend,output,Fin.addCases_right,get_ix,decode_encode]
  simp only [result,check,transfer,h,atOutput]

theorem sentence (ok : N.Feasible F) : Sentence J.U J.D J.C := by
  intro x
  obtain ⟨o,all⟩ := ok (J.values x)
  refine ⟨J.extend x o,J.keep x o,?_⟩
  intro row
  have eq : J.values (J.extend x o) = J.values x := by
    funext h
    rw [values,J.keep _ _ _ (J.input_U _)]
    rfl
  rw [holds_D,holds_C,eq,extended]
  exact all row

end Net.Index

namespace Torus

theorem promise {n m : Nat} {D : Domino B m} (tiles : Binary.Cover B) (r : Rich n D) :
    let J := compile n D tiles
    Sentence J.U J.D J.C :=
  (compile n D tiles).sentence (feasible r Empty)

end Torus
end JCA.Tiling
