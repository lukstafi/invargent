import JCA.Designated.Carriers

namespace JCA.Designated.Clauses
open Pattern Certificate

variable {m q n : Nat} {S : Type} {rank : S → Nat}

namespace Layout

variable (L : Layout m q n)

theorem solved : Solved (embed (L.matrix rank)) := by
  constructor
  · simp only [embed,matrix,List.map_map]
    apply nodup_map (queries_nd ..)
    exact fun e => L.unique (Sum.inl.inj (Option.some.inj e))
  · intro e m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ma
    refine ⟨rfl,?_⟩
    intro x occ hit
    obtain ⟨b,mb,h⟩ := List.mem_map.mp hit
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mb
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mp
    have same : x = Sum.inl (L.input (target r)) := (mem_vars ..).mp occ
    cases same
    exact L.outside _ _ (Sum.inl.inj (Option.some.inj h)).symm

theorem escape (order : Comparison n) (mode : Rule)
    (ok : ∀ b r, order (L.input b) (L.ask r)) :
    Escape L.U L.T order mode (embed (L.matrix rank)) := by
  have both (e) (m : e ∈ embed (L.matrix rank)) :
      ∃ r, Uses e (L.ask r) ∧ head? e = some (.inl (L.ask r)) ∧
        ∀ i, L.U i → Uses e i → order i (L.ask r) := by
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ma
    exact ⟨r,(uses_iff ..).mpr (.inl rfl),rfl,fun _ ⟨b,h⟩ _ => h ▸ ok b r⟩
  apply both_suffice
  · intro e m
    obtain ⟨r,hit,_,seen⟩ := both e m
    exact .inl (fun _ i hi used => ⟨_,L.moved r,hit,seen i hi used⟩)
  · refine ⟨L.solved,?_⟩
    intro e m k _ head
    obtain ⟨r,_,eq,seen⟩ := both e m
    cases Sum.inl.inj (Option.some.inj (eq.symm.trans head))
    exact seen

theorem synthesis_iff (F : Formula m q) (A : Alphabet rank) (order : Comparison n) (mode : Rule)
    (priv : Mask n) (ok : ∀ b r, order (L.input b) (L.ask r)) :
    HasLead L.U L.T order L.T mode (fun _ : Unit => []) (fun _ => L.matrix rank)
      (L.read F) priv ↔ Satisfiable F :=
  (top_iff A.base (L.escape order mode ok)).trans (L.validity_iff F priv A)

end Layout

theorem after (b) (r) :
    (layout m q false).input b < (layout m q false).ask r := by
  cases b <;> simp [layout] <;> omega

theorem before (b) (r) :
    (layout m q true).ask r < (layout m q true).input b := by
  have := index_lt r
  cases b <;> simp [layout] <;> omega

variable (F : Formula m q) (A : Alphabet rank) (mode : Rule)
  (priv : Mask (count m q))

include A

/-- A CNF formula needs only variable equalities. With the reflexive
    escape comparison all requests follow the two inputs. -/
theorem reduction :
    let L := layout m q false
    HasLead L.U L.T (reflexive L.U) L.T mode (fun _ : Unit => []) (fun _ => L.matrix rank)
      (L.read F) priv ↔ Satisfiable F := by
  refine (layout m q false).synthesis_iff F A _ _ _ ?_
  intro b r h
  exact Nat.not_lt_of_ge (Nat.le_of_lt (after b r)) h.1

/-- Under the strict comparison, put every request before both inputs.
    Its value in the original game is irrelevant to the reduction. -/
theorem strict_reduction :
    let L := layout m q true
    HasLead L.U L.T (strict L.U) L.T mode (fun _ : Unit => []) (fun _ => L.matrix rank)
      (L.read F) priv ↔ Satisfiable F := by
  let L := layout m q true
  refine L.synthesis_iff F A _ _ _ ?_
  intro b r
  exact ⟨before b r,L.input b,before b r,Nat.le_refl _,
    fun same => L.not_input r (same.mpr (L.src b))⟩

end JCA.Designated.Clauses
