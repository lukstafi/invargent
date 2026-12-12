import JCA.Groups.Product
import JCA.Groups.Encode
import JCA.Tandem.Reduction

namespace JCA.Groups
open Words Pattern Wire
variable {S : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (b : Letter rank)

def data (k : Nat) (i : Fin m) : Pattern rank (Wire (m+k)) := hole (z (Fin.castAdd k i))

/-- All equalities except the product itself are tested at the base
    assignment. In particular the first factor is copied to the gate. -/
def lowGate (j : Fin k) : Gate (Letter rank) (Fin m) → Eqn rank (Wire (m+k))
  | .unit x => ⟨data k x,lift s.base⟩
  | .letter a x u => ⟨step a (data k x),data k u⟩
  | .copy x u => ⟨data k x,data k u⟩
  | .product x _ _ => ⟨hole (z (Fin.natAdd m j)),data k x⟩

def link (j : Fin k) : Gate (Letter rank) (Fin m) → Clause rank (m+k)
  | .product _ u q =>
    [⟨hole (h (Fin.natAdd m j) 0),hole (y (Fin.castAdd k u) 0)⟩,
     ⟨hole (y (Fin.natAdd m j) 0),hole (y (Fin.castAdd k q) 0)⟩]
  | _ => []

variable (gs : Tandem.Tests rank m k)

def low := (LowerRun.indices k).map fun j => lowGate s j (gs j)

def sample : Clause rank (m+k) :=
  (LowerRun.indices m).map (fun i => (⟨hole (h (Fin.castAdd k i) 0),lift s.tip⟩ : Eqn rank _))
    ++ (LowerRun.indices k).flatMap fun j => link j (gs j)

theorem low_iff (v) :
    Holds (low s gs) v ↔ ∀ j, (lowGate s j (gs j)).lhs.eval v =
      (lowGate s j (gs j)).rhs.eval v := by
  simp only [Holds,low,List.forall_mem_map,LowerRun.covered,forall_const]

theorem sample_iff (v) :
    Holds (sample s gs) v ↔ (∀ i : Fin m, v (h (Fin.castAdd k i) 0) = s.tip) ∧
      ∀ j, Holds (link j (gs j)) v := by
  simp only [Holds,sample,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    LowerRun.covered,forall_const,Pattern.eval,eval_lift]

theorem forward (σ : Fin m → List (Letter rank)) (ok : ∀ j, (gs j).Holds σ) :
    HasAnswer (pre s b (sample s gs)) (post s (low s gs)) := by
  /- At a product, feed the second word with terminal g(a).
     The gate and the result must end at the very same tree. -/
  let v : Fin (m+k) → Tree rank := Fin.addCases (fun _ => s.tip)
    (fun j => match gs j with
      | .product _ u _ => applyWord (σ u) s.tip
      | _ => s.base)
  apply encode s b (Tandem.words gs σ) v
  · rw [low_iff]
    intro j
    have hj := ok j
    cases e : gs j <;>
      simp [e,lowGate,data,atInputs,Tandem.words,Tandem.extra,Gate.Holds,
        Fin.addCases_left,Fin.addCases_right,Pattern.eval] at hj ⊢
    · rw [hj]; rfl
    · rw [← hj]; rfl
    · rw [hj]
  · rw [sample_iff]
    refine ⟨by simp [v,atInputs,Fin.addCases_left],fun j => ?_⟩
    have hj := ok j
    cases e : gs j <;>
      simp [e,link,Holds,atInputs,Tandem.words,Tandem.extra,v,
        Gate.Holds,Fin.addCases_left,Fin.addCases_right,Pattern.eval] at hj ⊢
    rw [← apply_append,hj]

end JCA.Groups

namespace JCA.Groups
open Words Pattern Wire
variable {S : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (b : Letter rank) (gs : Tandem.Tests rank m k)

theorem backward (mono : Monadic.Mono rank) (ne : s.g ≠ b)
    (ok : HasAnswer (pre s b (sample s gs)) (post s (low s gs))) :
    ∃ σ, ∀ j, (gs j).Holds σ := by
  obtain ⟨w,v,lo,tags,ex,use⟩ := decode s b mono ok
  have read : Sample s b w v := ⟨tags,use⟩
  obtain ⟨pin,links⟩ := (sample_iff ..).mp ex
  refine ⟨Tandem.first k w,fun j => ?_⟩
  have fixed := (low_iff ..).mp lo j
  have h := links j
  cases eq : gs j with
  | product x u q =>
    simp [eq,lowGate,data,link,Holds,base,Pattern.eval] at fixed h
    have apart : Fin.natAdd m j ≠ Fin.castAdd k q := by
      intro bad
      have a := congrArg Fin.val bad
      change m + j.val = q.val at a
      omega
    have prod := read.product ne _ _ _ apart (pin u) (pin q) h.1 h.2
    rw [right_cancel s.base fixed] at prod
    exact prod
  | unit x =>
    simp [eq,lowGate,data,base,Pattern.eval] at fixed
    exact right_cancel s.base (v := []) fixed
  | letter a x u =>
    simp [eq,lowGate,data,base,Pattern.eval] at fixed
    exact right_cancel s.base (u := a :: _) fixed
  | copy x u =>
    simp [eq,lowGate,data,base,Pattern.eval] at fixed
    exact right_cancel s.base fixed

theorem gates (mono : Monadic.Mono rank) (ne : s.g ≠ b)
    (ls : List (Gate (Letter rank) (Fin m))) :
    HasAnswer (pre s b (sample s ls.get)) (post s (low s ls.get)) ↔ Gate.Feasible ls := by
  constructor
  · intro h
    obtain ⟨σ,good⟩ := backward s b _ mono ne h
    refine ⟨σ,fun g mem => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact good j
  · rintro ⟨σ,h⟩
    exact forward s b _ σ fun j => h _ (List.get_mem ..)

end JCA.Groups
