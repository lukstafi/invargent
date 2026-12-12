import JCA.Designated.Anchors

namespace JCA.Designated.Seed
open Pattern Certificate

variable {S X B : Type} {rank : S → Nat} {n m : Nat}

theorem index (xs : List X) (len : xs.length ≤ m) (a : Tree rank) :
    ∃ f : X → Option (Fin m), ∀ t : X → Tree rank,
      ∃ β, (∀ i, β i = a ∨ ∃ x ∈ xs, β i = t x) ∧
        ∀ x ∈ xs, pull a f β x = t x := by
  classical
  let f (x) := if h : x ∈ xs then
    some (Fin.castLE len (List.mem_iff_get.mp h).choose) else none
  let values (t : X → Tree rank) (i : Fin m) :=
    if h : i.val < xs.length then t (xs.get ⟨i.val,h⟩) else a
  refine ⟨f,fun t => ⟨values t,?_,?_⟩⟩
  · intro i
    unfold values
    split
    · exact .inr ⟨_,List.get_mem _ _,rfl⟩
    · exact .inl rfl
  · intro x h
    let j := (List.mem_iff_get.mp h).choose
    have eq : xs.get j = x := (List.mem_iff_get.mp h).choose_spec
    simp only [pull,f,dif_pos h,Option.map,Option.getD]
    change values t (Fin.castLE len j) = _
    unfold values
    rw [dif_pos (show (Fin.castLE len j).val < xs.length from j.isLt)]
    exact congrArg t eq

variable {U K T : Mask n} {order : Comparison n} {mode : Rule}
    [DecidablePred T] {pub : Comparison n} {priv : Mask n}
    {E : Matrix rank n B} {μ : Var n B → Pattern rank (Var n B)}

theorem labels (A : Alphabet rank) (v : Leading U T (reads pub priv) E) (un : MGU E μ) :
    ∃ label : B → Var n B, ∀ b : B, μ (.inr b) = hole (label b) := by
  have bare (b) : ∃ p, μ (.inr b) = hole p := by
    cases e : μ (.inr b) with
    | hole p => exact ⟨_,rfl⟩
    | node g args =>
      obtain ⟨a,avoid⟩ := A.avoid g
      obtain ⟨_,h⟩ := free_inputs U T _ E A.base v (fun _ => a)
      have bad := congrFun (un.ground h) (.inr b)
      rw [e,eval] at bad
      exact (avoid _ bad.symm).elim
  exact ⟨fun b => (bare b).choose,fun b => (bare b).choose_spec⟩

variable (a : Tree rank) (Q : Maximal.Tuple rank n X)

/-- Give a finite private name to each hole in the public MGU. Any
    private coordinate with an invisible label can be frozen at a. -/
theorem visible (A : Alphabet rank) (v : Leading U T (reads pub priv) E)
    (above : Maximal.Above (projects E) (inst Q)) :
    ∃ f : B → Option (Fin (Maximal.width Q)),
      projects (relabel a f E) = projects E ∧ Anchored a Q (relabel a f E) := by
  obtain ⟨b,h⟩ := above (sample a Q) ⟨fun _ => a,fun _ => rfl⟩
  obtain ⟨μ,un⟩ := mgu_of_holds h
  obtain ⟨label,bare⟩ := labels A v un
  have eq := Maximal.projects_mgu un
  rw [eq] at above
  let xs := Thesis.Tuples.holes (names n) (Maximal.public μ)
  have mem (i x) (o : occurs x (μ (.inl i))) : x ∈ xs :=
    List.mem_flatMap.mpr ⟨i,mem_names _,(mem_vars ..).mpr o⟩
  have len : xs.length ≤ Maximal.width Q := (Maximal.bounds A _ Q above).2.2
  obtain ⟨f,assign⟩ := index xs len a
  let change := fun b => f (label b)
  have holds {t : Var n B → Tree rank} {g : Fin n → Tree rank} (same : ∀ i, g i = (μ (.inl i)).eval t)
      {β} (agree : ∀ x ∈ xs, pull a f β x = t x) :
      Holds (relabel a change E) (Sum.elim g β) := by
    rw [relabel_iff]
    refine (un.instances _).mpr ⟨pull a f β,?_⟩
    rintro (i|b)
    · exact (same i).trans (congr_eval _ (fun x o => (agree x (mem i x o)).symm))
    · rw [bare]; rfl
  refine ⟨change,?_,?_⟩
  · funext g
    apply propext
    constructor
    · exact fun ⟨β,w⟩ => ⟨_,(relabel_iff ..).mp w⟩
    · rw [eq]
      rintro ⟨t,same⟩
      obtain ⟨β,_,agree⟩ := assign t
      exact ⟨β,holds same agree⟩
  · let t := Sum.elim (sample a Q) b
    obtain ⟨β,values,agree⟩ := assign t
    have same (i) : sample a Q i = (μ (.inl i)).eval t :=
      (congrFun (un.ground h) (.inl i)).symm
    refine ⟨_,holds same agree,?_⟩
    rintro (i|j)
    · exact sample_mem _ _ _
    · change β j ∈ anchors a Q
      rcases values j with e | ⟨x,m,e⟩
      · rw [e]; exact .head _
      obtain ⟨i,_,o⟩ := List.mem_flatMap.mp m
      rw [e]
      exact .tail _ (List.mem_flatMap.mpr ⟨i,mem_names _,by
        rw [same]; exact sub_part ((mem_vars ..).mp o) _⟩)

theorem bounded_names (A : Alphabet rank) (s : Escape U K order mode E)
    (v : Leading U T (reads pub priv) E) (above : Maximal.Above (projects E) (inst Q)) :
    ∃ F : Matrix rank n (Fin (Maximal.width Q)), projects F = projects E ∧
      Anchored a Q F ∧ Escape U K order mode F ∧ Leading U T (reads pub priv) F := by
  have public : ∃ G : Matrix rank n B, projects G = projects E ∧
      Escape U K order mode G ∧ Leading U T (reads pub priv) G ∧
      (mode ≠ .weak → PublicHeads G) := by
    by_cases weak : mode = .weak
    · exact ⟨E,rfl,s,v,fun h => (h weak).elim⟩
    have solved : Solved E := by
      cases mode with
      | weak => exact (weak rfl).elim
      | strong => exact s.1
      | both => exact s.2.1
    have sub : (E.filter publicHead).Sublist E := List.filter_sublist
    exact ⟨_,delete_private solved,escape_sublist sub s,leading_sublist sub v,
      fun _ _ m => (publicHead_iff _).mp (List.mem_filter.mp m).2⟩
  obtain ⟨G,e,esc,lead,heads⟩ := public
  obtain ⟨f,eq,anchor⟩ := visible a Q A lead (by rwa [e])
  exact ⟨_,eq.trans e,anchor,(rewrite a f).escape heads esc,leading_relabel a f lead⟩

end JCA.Designated.Seed
