import JCA.Direct.Equations

namespace JCA.Direct
open Words Monadic
variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (ts : List (Tip (Const rank) n)) (is : List I) (D C : I → Constraint rank (Fin n))

def clauses : CNF (Wire (Const rank) I n) :=
  choices ts ++ order ts U ++
    is.flatMap fun i => topology ts i (arcs mono (D i)) (arcs mono (C i))

def guards : List (Guard (Letter rank) (Unknown I n) (Wire (Const rank) I n)) :=
  is.flatMap (connections ts)

def plain : System (Letter rank) (Unknown I n) :=
  is.flatMap fun i => equations U mono i (D i) ++ equations U mono i (C i)

def Good (σ : Assign (Letter rank) I n) (v : Wire (Const rank) I n → Bool) :=
  Guarded σ v (clauses U mono ts is D C) (guards ts is) (plain U mono is D C)

variable {U mono ts is D C}
    (all : ∀ t, t ∈ ts) (cover : ∀ i, i ∈ is)

include all cover

theorem read {σ v} (ok : Good U mono ts is D C σ v) :
    ∃ tips, Selects v tips ∧ admissible U tips ∧
      ∀ i, GraphOK tips (arcs mono (D i)) (arcs mono (C i)) ∧
        Works mono U tips (common σ) D C i (privateWord σ i) := by
  simp only [Good,Guarded,clauses,allows_both,allows_each,guards,plain,Satisfies,
    List.forall_mem_flatMap,List.forall_mem_append,cover,forall_const] at ok
  obtain ⟨⟨⟨pick,ord⟩,graphs⟩,gs,eqs⟩ := ok
  obtain ⟨tips,sel⟩ := (choices_iff _ _ all).mp pick
  refine ⟨tips,sel,(order_iff all sel).mp ord,fun i => ?_⟩
  have same := (connections_iff all sel σ i).mp (gs i)
  exact ⟨((topology_iff all sel i _ _).mp (graphs i)).2,
    (equations_iff U mono same _).mp (eqs i).1,
    (equations_iff U mono same _).mp (eqs i).2⟩

def assign (tips : Tips rank n) (μ : Fin n → List (Letter rank))
    (σ : I → Fin n → List (Letter rank)) : Assign (Letter rank) I n
  | .shared x => μ x
  | .parameter i h => σ i h
  | .localWord i x => prefixOf (σ i) (tips x)

theorem write {tips μ} (ord : admissible U tips)
    (ok : ∀ i, GraphOK tips (arcs mono (D i)) (arcs mono (C i)) ∧
        ∃ σ, Works mono U tips μ D C i σ) :
    ∃ σ v, Good U mono ts is D C σ v := by
  let σ := assign tips μ (fun i => (ok i).2.choose)
  let v := valuation ts tips (fun i => arcs mono (D i))
  have sel : Selects v tips := valuation_selects ..
  have same (i) : Agrees tips σ i := fun _ => rfl
  refine ⟨σ,v,?_⟩
  simp only [Good,Guarded,clauses,allows_both,allows_each,guards,plain,Satisfies,
    List.forall_mem_flatMap,List.forall_mem_append,cover,forall_const]
  refine ⟨⟨⟨(choices_iff _ _ all).mpr ⟨tips,sel⟩,(order_iff all sel).mpr ord⟩,?_⟩,
    fun i => (connections_iff all sel σ i).mpr (same i),?_⟩
  · intro i
    apply (topology_iff all sel i _ _).mpr
    exact ⟨table_write _ _ _ _ (valuation_accurate ts tips (fun j => arcs mono (D j)) i),
      (ok i).1⟩
  · intro i
    have works := (ok i).2.choose_spec
    exact ⟨(equations_iff U mono (same i) _).mpr works.1,
      (equations_iff U mono (same i) _).mpr works.2⟩

theorem guarded_iff (A : Alphabet rank) :
    (∃ σ v, Good U mono ts is D C σ v) ↔ HasPrefixAnswer U D C := by
  rw [canonical mono U D C A]
  constructor
  · rintro ⟨σ,v,h⟩
    obtain ⟨tips,_,ord,ok⟩ := read all cover h
    exact ⟨tips,_,ord,fun i => ⟨(ok i).1,_,(ok i).2⟩⟩
  · rintro ⟨tips,μ,ord,ok⟩
    exact write all cover ord ok

end JCA.Direct
