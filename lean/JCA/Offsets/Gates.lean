import JCA.Offsets.Decode
import JCA.Offsets.Encode
import JCA.Tandem.Reduction

namespace JCA.Offsets
open Words Wire Pattern
variable {S A : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (gs : Fin k → Gate A (Fin m))

def data (k : Nat) (x : Fin m) : Pattern rank (Wire (m+k)) := hole (z (Fin.castAdd k x))

def test (j : Fin k) : Gate A (Fin m) → Eqn rank (Wire (m+k))
  | .unit x => ⟨data k x,lift s.base⟩
  | .letter _ x u => ⟨step s.g (data k x),data k u⟩
  | .copy x u => ⟨data k x,data k u⟩
  | .product x _ _ => ⟨hole (z (Fin.natAdd m j)),data k x⟩

def link (rank : S → Nat) (j : Fin k) : Gate A (Fin m) → Clause rank (m+k)
  | .product _ u r =>
    [⟨hole (h (Fin.natAdd m j)),hole (y (Fin.castAdd k u))⟩,
     ⟨hole (y (Fin.natAdd m j)),hole (y (Fin.castAdd k r))⟩]
  | _ => []

def checks := (LowerRun.indices k).map fun j => test s j (gs j)

def sample : Clause rank (m+k) :=
  (LowerRun.indices m).map (fun i => (⟨hole (h (Fin.castAdd k i)),lift s.base⟩ : Eqn rank _))
    ++ (LowerRun.indices k).flatMap fun j => link rank j (gs j)

theorem checks_iff (v) :
    Holds (checks s gs) v ↔ ∀ j, (test s j (gs j)).lhs.eval v = (test s j (gs j)).rhs.eval v := by
  simp only [Holds,checks,List.forall_mem_map,LowerRun.covered,forall_const]

theorem sample_iff (v) :
    Holds (sample s gs) v ↔ (∀ i : Fin m, v (h (Fin.castAdd k i)) = s.base) ∧
      ∀ j, Holds (link rank j (gs j)) v := by
  simp only [Holds,sample,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    LowerRun.covered,forall_const,Pattern.eval,eval_lift]

def arithmetic (l : Fin m → Nat) : Gate A (Fin m) → Prop
  | .unit x => l x = 0
  | .letter _ x u => l x + 1 = l u
  | .copy x u => l x = l u
  | .product x u r => l x + l u = l r

def lhs (l : Fin m → Nat) : Gate A (Fin m) → Nat
  | .product x _ _ => l x
  | _ => 0

def rhs (l : Fin m → Nat) : Gate A (Fin m) → Nat
  | .product _ u _ => l u
  | _ => 0

theorem letter (d : Nat) : next s.g (value s d) = value s (d+1) := by
  rw [value,value,power,power,List.replicate_succ,applyWord]

theorem forwardBy (w : Labels (m+k)) (l : Fin m → Nat) (ok : ∀ j, arithmetic l (gs j)) :
    HasAnswer (preBy s w (sample s gs)) (post s (checks s gs)) := by
  let a : Fin (m+k) → Nat := Fin.addCases l fun j => lhs l (gs j)
  let b : Fin (m+k) → Nat := Fin.addCases (fun _ => 0) fun j => rhs l (gs j)
  apply encodeBy s a b w
  · rw [checks_iff]
    intro j
    have hj := ok j
    cases e : gs j <;>
      simp [e,test,data,small,play,model,arithmetic,a,lhs,Fin.addCases_left,
        Fin.addCases_right,Pattern.eval,letter] at hj ⊢
    · rw [hj]; rfl
    · rw [hj]
    · rw [hj]
  · rw [sample_iff]
    refine ⟨fun i => ?_,fun j => ?_⟩
    · simp only [largeBy,play,model,eval_lift,b,Fin.addCases_left]; rfl
    · have hj := ok j
      cases e : gs j <;>
        simp [e,link,Holds,largeBy,play,model,a,b,lhs,rhs,arithmetic,
          Fin.addCases_left,Fin.addCases_right,Pattern.eval] at hj ⊢
      rw [hj]

theorem forward (l : Fin m → Nat) (ok : ∀ j, arithmetic l (gs j)) :
    HasAnswer (pre s (sample s gs)) (post s (checks s gs)) := forwardBy s gs tag l ok

end JCA.Offsets

namespace JCA.Offsets
open Words Wire Pattern
variable {S A : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (gs : Fin k → Gate A (Fin m))

def height (t : Tree rank) := t.nodes - 1
theorem succ_height (t : Tree rank) : height t + 1 = t.nodes := by
  cases t
  simp [height,Tree.nodes]

theorem arithmetic_of {a b} (lo : Holds (checks s gs) a) (hi : Holds (sample s gs) b)
    (sum : ∀ i, (b (y i)).nodes + 1 = (a (z i)).nodes + (b (h i)).nodes) :
    ∀ j, arithmetic (fun i => height (a (z (Fin.castAdd k i)))) (gs j) := by
  obtain ⟨pin,tie⟩ := (sample_iff ..).mp hi
  have fixed (i : Fin m) :
      (b (y (Fin.castAdd k i))).nodes = (a (z (Fin.castAdd k i))).nodes := by
    have eq := sum (Fin.castAdd k i)
    rw [pin,base_size] at eq
    omega
  let l (i : Fin m) := height (a (z (Fin.castAdd k i)))
  have read (i : Fin m) : (a (z (Fin.castAdd k i))).nodes = l i + 1 :=
    (succ_height _).symm
  change ∀ j, arithmetic l (gs j)
  intro j
  have d := congrArg Tree.nodes ((checks_iff ..).mp lo j)
  have c := tie j
  cases eq : gs j with
  | product x u r =>
    simp [eq,test,link,data,Pattern.eval,Holds] at d c
    have step := sum (Fin.natAdd m j)
    rw [c.2,c.1,fixed,fixed,d,read,read,read] at step
    simp only [arithmetic]
    omega
  | _ =>
    simp only [eq,test,data,eval_lift,eval_step,Pattern.eval,base_size,
      Tandem.Growth.next_nodes,read,arithmetic] at d ⊢
    omega

theorem observedBy {w : Labels (m+k)} (fresh : Fresh w) (mono : Monadic.Mono rank) {B : Type} {E : Constraint rank (Wire (m+k) ⊕ B)}
    (answer : Answers (preBy s w (sample s gs)) (post s (checks s gs)) (projects E))
    {a} (sat : projects E a) (d : Holds (meet rank (m+k)) a) :
    ∀ j, arithmetic (fun i => height (a (z (Fin.castAdd k i)))) (gs j) := by
  obtain ⟨b,lo,hi,sum⟩ := readoutBy s fresh mono answer sat d
  exact arithmetic_of s gs lo hi sum

theorem observed (mono : Monadic.Mono rank) {B : Type} {E : Constraint rank (Wire (m+k) ⊕ B)}
    (answer : Answers (pre s (sample s gs)) (post s (checks s gs)) (projects E))
    {a} (sat : projects E a) (d : Holds (meet rank (m+k)) a) :
    ∀ j, arithmetic (fun i => height (a (z (Fin.castAdd k i)))) (gs j) := observedBy s gs (fresh_tag _) mono answer sat d

theorem backwardBy {w : Labels (m+k)} (fresh : Fresh w) (mono : Monadic.Mono rank)
    (ok : HasAnswer (preBy s w (sample s gs)) (post s (checks s gs))) :
    ∃ l, ∀ j, arithmetic l (gs j) := by
  obtain ⟨a,b,lo,hi,sum⟩ := decodeBy s fresh mono ok
  exact ⟨_,arithmetic_of s gs lo hi sum⟩

theorem backward (mono : Monadic.Mono rank)
    (ok : HasAnswer (pre s (sample s gs)) (post s (checks s gs))) :
    ∃ l, ∀ j, arithmetic l (gs j) := backwardBy s gs (fresh_tag _) mono ok

theorem length_iff [Subsingleton A] (g : Gate A (Fin m)) (σ : Fin m → List A) :
    g.Holds σ ↔ arithmetic (fun x => (σ x).length) g := by
  have same (u v : List A) : u = v ↔ u.length = v.length :=
    ⟨congrArg _,fun e => List.ext_getElem e (fun _ _ _ => Subsingleton.elim _ _)⟩
  cases g <;> simp only [Gate.Holds,arithmetic,same,List.length_cons,List.length_nil,
    List.length_append]

theorem gatesBy [Subsingleton A] (letter : A) (mono : Monadic.Mono rank)
    (ls : List (Gate A (Fin m))) {w : Labels (m+ls.length)} (fresh : Fresh w) :
    HasAnswer (preBy s w (sample s ls.get)) (post s (checks s ls.get)) ↔ Gate.Feasible ls := by
  constructor
  · intro h
    obtain ⟨l,ok⟩ := backwardBy s _ fresh mono h
    refine ⟨fun x => List.replicate (l x) letter,fun g mem => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    rw [length_iff]
    simpa only [List.length_replicate] using ok i
  · rintro ⟨σ,h⟩
    exact forwardBy s _ w (fun x => (σ x).length)
      fun j => (length_iff ..).mp (h _ (List.get_mem ..))

theorem gates [Subsingleton A] (letter : A) (mono : Monadic.Mono rank)
    (ls : List (Gate A (Fin m))) :
    HasAnswer (pre s (sample s ls.get)) (post s (checks s ls.get)) ↔ Gate.Feasible ls := gatesBy s letter mono ls (fresh_tag _)

end JCA.Offsets
