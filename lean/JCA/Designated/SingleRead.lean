import JCA.Designated.Occurrences

namespace JCA.Designated.Binary
open Pattern Certificate Clauses Frontier

variable {m q p : Nat} {F : Formula m q} {o : Table m q p}
    {σ G : Bodies rank (size m p)}

theorem combined_eq (l : Allowed (K m p) (read m p) σ) (x : Fin (size m p))
    (ne : x ≠ k m p) : DAG.combined σ G x = G x := by
  rw [DAG.combined,l.1 x ne,sub]

theorem criterion (l : Allowed (K m p) (read m p) σ)
    (source : G (tag m p) = hole (tag m p)) :
    Unifies (matrix o) (DAG.combined σ G) ↔
      (σ (k m p)).sub G = seq (goal (hole (tag m p))) (names q) ∧
      ∀ i, G (port m i) =
        cell (hole (tag m p)) (fun x => G (data p x)) (o i).1 (o i).2 := by
  have kt := k_tag m p
  have a : DAG.combined σ G (tag m p) = hole (tag m p) :=
    (combined_eq l _ (by omega)).trans source
  have b (x) : DAG.combined σ G (data p x) = G (data p x) :=
    combined_eq l _ (by have := data_k p x; omega)
  have c (i : Fin p) : DAG.combined σ G (port m i) = G (port m i) :=
    combined_eq l _ (by have := tag_port m i; omega)
  simp only [Unifies,matrix,List.forall_mem_cons,List.forall_mem_map,mem_names,forall_const,
    rhs,seq_sub,goal_sub,cell_sub,sub,a,b,c]
  rfl

theorem necessary {rigid : Bool} (covers : Covers F o)
    (h : DAG.Permission (U m p rigid) (K m p) (read m p) (matrix o) σ G) :
    Satisfiable F := by
  let v := fun i : Fin m => G (data p i)
  have src := h.plays.1 (tag m p) (.inl rfl)
  obtain ⟨eq,port_eq⟩ := (criterion h.allowed src).mp h.unifies
  have allowed (x) (ne : x ≠ tag m p) : Available F v (tag m p) (G x) := by
    by_cases late : tag m p < x
    · obtain ⟨i,rfl⟩ := later x late
      exact .inr ⟨_,_,(covers _ _).mpr ⟨i,Prod.eta _ |>.symm⟩,port_eq i⟩
    · by_cases src : U m p rigid x
      · rw [h.plays.1 _ src]
        exact .inl (Ne.symm ne)
      · exact .inl (fun occ => late (h.plays.2 x src _ occ).2)
  apply decode (v := v) (r := tag m p)
  rw [← eq]
  apply (made_sub G _ (h.allowed.2 (k m p) rfl)).compose
  rintro _ ⟨x,l,rfl⟩
  exact .leaf (allowed x l)

theorem sufficient (rigid : Bool) (covers : Covers F o) (sat : Satisfiable F) :
    ∃ τ V, DAG.Permission (U m p rigid) (K m p) (read m p) (matrix o) τ V := by
  classical
  obtain ⟨truth,yes⟩ := sat
  have hit (j) : ∃ i, (o i).1 = j ∧ truth (o i).2.1 = (o i).2.2 := by
    obtain ⟨l,m,s⟩ := yes j
    obtain ⟨i,e⟩ := (covers j l).mp m
    exact ⟨i,by rw [e],by rw [e]; exact s⟩
  let truthAt : Fin m → Expr (size m p) := assignment truth
  let need := fun i : Fin p => cell (hole (tag m p)) truthAt (o i).1 (o i).2
  let V : Bodies rank (size m p) := fun x =>
    if U m p rigid x then hole x
    else if h : ∃ i, port m i = x then need h.choose
    else if h : ∃ i, data p i = x then truthAt h.choose else a
  let body := seq (fun j => hole (port m (hit j).choose)) (names q)
  let τ := fun x => if x = k m p then body else hole x
  have source : V (tag m p) = hole (tag m p) := by simp [V,U]
  have car (i : Fin p) : V (port m i) = need i := by
    have ne : ¬ U m p rigid (port m i) := by
      have := tag_port m i
      have := k_tag m p
      unfold U; omega
    have h : ∃ j, port m j = port m i := ⟨i,rfl⟩
    simp only [V,if_neg ne,dif_pos h,port_inj h.choose_spec]
  have val (i : Fin m) : V (data p i) = truthAt i := by
    have := data_k p i
    have := k_tag m p
    have ne : ¬ U m p rigid (data p i) := by unfold U; omega
    have miss : ¬ ∃ j, port m j = data p i := by
      rintro ⟨j,e⟩
      have := tag_port m j
      omega
    have h : ∃ j, data p j = data p i := ⟨i,rfl⟩
    simp only [V,if_neg ne,dif_neg miss,dif_pos h,data_inj h.choose_spec]
  have allowed : Allowed (K m p) (read m p) τ := by
    refine ⟨fun i hi => if_neg hi,?_⟩
    intro i hi x occ
    cases (show i = k m p from hi)
    rw [show τ (k m p) = body from if_pos rfl] at occ
    obtain ⟨j,h⟩ := seq_occ occ
    have eq : x = port m (hit j).choose := h
    have := tag_port m (hit j).choose
    exact (show x ≠ tag m p by omega)
  refine ⟨τ,V,allowed,⟨?_,?_⟩,(criterion allowed source).mpr ⟨?_,?_⟩⟩
  · intro i hi
    exact if_pos (show U m p rigid i from hi)
  · intro x ne j occ
    change ¬ U m p rigid x at ne
    unfold V at occ
    rw [if_neg ne] at occ
    split at occ
    · rename_i h
      have eq : j = tag m p := by
        cases e : (o h.choose).2.2 <;> cases t : truth (o h.choose).2.1 <;>
          simpa [need,cell,payload,truthAt,assignment,e,t,occurs] using occ
      exact ⟨Or.inl eq,show j < x by rw [eq,← h.choose_spec]; exact tag_port ..⟩
    · split at occ
      · rename_i h
        cases e : truth h.choose <;> simp [truthAt,assignment,e] at occ
      · exact (a_occ _ occ).elim
  · rw [show τ (k m p) = body from if_pos rfl]
    unfold body
    rw [seq_sub]
    apply congrArg (fun f => seq f (names q))
    funext j
    rw [sub,car]
    exact (satisfy truth _ _ _ (hit j).choose_spec.2).trans
      (congrArg (goal _) (hit j).choose_spec.1)
  · intro i
    simp only [car,val]
    rfl

end JCA.Designated.Binary
