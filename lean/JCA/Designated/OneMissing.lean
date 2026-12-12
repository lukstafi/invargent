import JCA.Designated.SingleRead

namespace JCA.Designated.Binary
open Pattern Certificate Clauses

variable {m q p : Nat} (o : Table m q p)

theorem early (e) (mem : e ∈ matrix o) (x) (h : occurs x e.rhs) : x ≤ tag m p ∧ x ≠ k m p := by
  have := k_tag m p
  rcases List.mem_cons.mp mem with rfl | rest
  · have := main_occ x h
    omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp rest
    have := data_k p (o i).2.1
    have := rhs_occ o i x h
    omega

theorem no_key (i : Fin p) :
    ¬ Uses (embedEq (Eqn.mk (hole (port m i)) (rhs o i))) (k m p) := by
  rw [uses_iff]
  rintro (l | r)
  · have := k_tag m p
    have := tag_port m i
    have := Sum.inl.inj l
    omega
  · exact (early o _ (.tail _ (List.mem_map.mpr ⟨i,mem_names _,rfl⟩)) _
      ((embed_occ ..).mp r)).2 rfl

theorem solved : Solved (embed (matrix o)) := by
  have gt (i : Fin p) : k m p < port m i := by
    have := k_tag m p
    have := tag_port m i
    omega
  constructor
  · rw [embed,matrix,List.map_cons,List.map_map,List.map_cons,List.map_map]
    apply List.nodup_cons.mpr
    constructor
    · intro hit
      obtain ⟨i,_,eq⟩ := List.mem_map.mp hit
      have := gt i
      have e : port m i = k m p := Sum.inl.inj (Option.some.inj eq)
      omega
    · apply Clauses.nodup_map (Maximal.Samples.names_nodup _)
      exact fun e => port_inj (Sum.inl.inj (Option.some.inj e))
  · intro a hit
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp hit
    have head (f) (mf : f ∈ matrix o) :
        head? (embedEq f) = some (.inl (k _ _)) ∨
          ∃ i, head? (embedEq f) = some (.inl (port _ i)) := by
      rcases List.mem_cons.mp mf with rfl | rest
      · exact .inl rfl
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp rest
        exact .inr ⟨i,rfl⟩
    constructor
    · rcases head e em with h | ⟨_,h⟩ <;> rw [h] <;> rfl
    · intro x occ found
      obtain ⟨b,mb,h⟩ := List.mem_map.mp found
      obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mb
      rcases head f mf with l | ⟨i,r⟩
      · cases Option.some.inj (l.symm.trans h)
        exact (early o _ em _ ((embed_occ ..).mp ((mem_vars ..).mp occ))).2 rfl
      · cases Option.some.inj (r.symm.trans h)
        have := (early o _ em _ ((embed_occ ..).mp ((mem_vars ..).mp occ))).1
        have := tag_port m i
        omega

def comparison (m p : Nat) (rigid : Bool) :=
  if rigid then reflexive (U m p rigid) else strict (U m p rigid)

theorem permitted (rigid : Bool) (u) (hi : U m p rigid u) :
    comparison m p rigid u (k m p) := by
  have lt := k_tag m p
  cases rigid with
  | false =>
    have h : u = tag m p := hi.resolve_right (by simp)
    subst u
    exact ⟨lt,tag m p,lt,Nat.le_refl _,fun same =>
      (show ¬ U m p false (k m p) by simp [U]; omega) (same.mpr (.inl rfl))⟩
  | true =>
    change reflexive _ _ _
    rintro ⟨before,j,l,r,diff⟩
    have eq : u = tag m p := hi.resolve_right (by intro h; have := h.2; omega)
    have same : j = tag m p := by
      subst u
      simp only [k,tag,Fin.lt_def,Fin.le_def] at l r
      simp only [tag,Fin.ext_iff]
      omega
    exact diff ⟨fun _ => .inl same,fun _ => .inr ⟨rfl,rfl⟩⟩

theorem escape (rigid : Bool) (mode : Rule) :
    Escape (U m p rigid) (K m p) (comparison m p rigid) mode (embed (matrix o)) := by
  apply both_suffice
  · intro e _
    left
    rintro ⟨i,h,uses⟩ u hu _
    cases (show i = k m p from h)
    exact ⟨_,rfl,uses,permitted rigid u hu⟩
  · refine ⟨solved o,?_⟩
    intro e _ i h _ u hu _
    cases (show i = k m p from h)
    exact permitted rigid u hu

variable (F : Formula m q) (rigid : Bool)

theorem validity (privateRead : Mask (size m (occurrences F).length)) :
    let s := (occurrences F).length
    Leading (U m s rigid) (K m s) (reads (read m s) privateRead) (embed (matrix (entry F))) ↔
      Satisfiable F := by
  dsimp only
  rw [DAG.permission_iff alphabet]
  exact ⟨fun ⟨_,_,h⟩ => necessary (covers F) h,sufficient rigid (covers F)⟩

/-- Binary CNF reduction with a single missing read, one substituted
    coordinate, one new move per literal occurrence, and a true premise.
    The strict version has one universal. In the reflexive version k
    joins the universal block so its original value is independent. -/
theorem reduction (mode : Rule) (privateRead : Mask (size m (occurrences F).length)) :
    let s := (occurrences F).length
    HasLead (U m s rigid) (K m s) (comparison m s rigid) (K m s) mode
      (fun _ : Unit => []) (fun _ => matrix (entry F)) (read m s) privateRead ↔ Satisfiable F :=
  (top_iff base (escape (entry F) rigid mode)).trans (validity F rigid privateRead)

end JCA.Designated.Binary
