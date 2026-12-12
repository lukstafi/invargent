import JCA.Certificate.Common

namespace JCA.Certificate
open Pattern
variable {S I : Type} {rank : S → Nat} {n : Nat}
    {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)} {B : Bodies rank n}
    {η : Inputs rank n}

/-- Collect the path requests across rows. A proof about a pooled plan
    can still replay just the bindings from one row. -/
theorem pool {mark : Tree rank → Prop} (rows : List I)
    (requests : I → Choices rank) (correct : ∀ i, Correct mark (requests i))
    (width : ∀ i v, (requests i v).length ≤ n) :
    ∃ r : Choices rank, Correct mark r ∧ (∀ v, (r v).length ≤ rows.length*n) ∧
      ∀ i ∈ rows, Keeps r (requests i) := by
  induction rows with
  | nil =>
    refine ⟨fun _ => [],(fun _ _ h => by cases h),?_,?_⟩
    · intro v; exact Nat.zero_le _
    · intro i h; cases h
  | cons i rows ih =>
    obtain ⟨r,ok,size,keep⟩ := ih
    refine ⟨fun v => requests i v ++ r v,?_,?_,?_⟩
    · intro v ds h
      exact Or.elim (List.mem_append.mp h) (correct i v ds) (ok v ds)
    · intro v
      have a := width i v
      have b := size v
      simp only [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro j mem v ds h
      rcases List.mem_cons.mp mem with rfl | tail
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (keep j tail v ds h)

def joined (D : I → Constraint rank (Fin n)) (rows : List I) := rows.flatMap D

def jointDepth (n m k : Nat) := (n+n+m)*(k*n+1)

theorem joint_shorten (A : Alphabet rank) {rows : List I} (all : ∀ i, i ∈ rows)
    (W : Written (joined D rows) (joined C rows)) (ok : Joint U D C B η) :
    ∃ B' η', Joint U D C B' η' ∧
      (∀ x, (η' x).depth ≤ jointDepth n W.nodes.length rows.length) ∧
      (∀ x, ((B' x).eval η').depth ≤ jointDepth n W.nodes.length rows.length) ∧
      (∀ t ∈ W.nodes, ((t.sub B').eval η').depth ≤ jointDepth n W.nodes.length rows.length) := by
  have pre (i : I) : Contains W.nodes (D i) :=
    fun e mem => W.premise _ (List.mem_flatMap.mpr ⟨i,all i,mem⟩)
  have post (i : I) : Contains W.nodes (C i) :=
    fun e mem => W.goal _ (List.mem_flatMap.mpr ⟨i,all i,mem⟩)
  let X := fun i => (D i).map (Eqn.map B)
  let Y := fun i => (C i).map (Eqn.map B)
  let marks := W.values B η
  have byRow (i : I) : ∃ r : Choices rank, Correct (· ∈ marks) r ∧
      (∀ v, (r v).length ≤ n) ∧ ∀ plans, Keeps plans r →
      ∃ ps, Recorded η plans (X i) ps ∧ Unifies (Y i) (compose ps) := by
    have h := ok.each i
    obtain ⟨ps,run,len⟩ := guided_fin h.active
    have roots : Marked (· ∈ marks) η (X i) := by
      intro f mf
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mf
      exact W.marked B η ((pre i e mem).1)
    obtain ⟨r,corr,size,replay⟩ := collect (W.inputs B η) roots h.active run
    exact ⟨r,corr,fun v => Nat.le_trans (size v) len,fun plans k =>
      ⟨ps,replay plans k,(run.mgu.entails A).mp h.relevance⟩⟩
  obtain ⟨r,corr,size,keep⟩ := pool rows (fun i => (byRow i).choose)
    (fun i => (byRow i).choose_spec.1) (fun i => (byRow i).choose_spec.2.1)
  obtain ⟨packing⟩ := packing_of A.base
  let P := W.plan B η packing r corr
  have syn : W.KeepsSyntax B P.project := by
    intro g args mem
    exact P.keep (g := g) (args := fun i => (args i).sub B) ⟨g,args,mem,rfl⟩
  have depth (t : Term rank n) (h : t.eval η ∈ marks) :
      ((P.project t).eval P.witness).depth ≤ jointDepth n W.nodes.length rows.length := by
    have le := P.depth (rows.length*n) size t h
    have eq : P.marks.length = n+n+W.nodes.length := W.values_length B η
    rw [eq] at le
    exact le
  have scope := changed_scope ok.scope _ P.hole P.scope
  refine ⟨fun i => P.project (B i),P.witness,⟨scope,?_⟩,?_,
    fun i => depth _ (W.bodies B η i),?_⟩
  · intro i
    obtain ⟨ps,record,solved⟩ := (byRow i).choose_spec.2.2 r (keep i (all i))
    refine ⟨scope,(W.eval_changed B syn (pre i) _).mpr (P.consistency (ok.each i).active),?_⟩
    intro θ active
    apply (W.eval_changed B syn (post i) _).mpr
    exact P.relevance θ record solved ((W.eval_changed B syn (pre i) θ).mp active)
  · intro i
    have d := depth (.hole i) (W.inputs B η i)
    rwa [P.hole,eval] at d
  · intro t mem
    rw [W.syntax_sub B syn t mem]
    exact depth _ (W.marked B η mem)

end JCA.Certificate
