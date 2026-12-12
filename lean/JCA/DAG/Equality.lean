import JCA.DAG.Rules

namespace JCA.DAG

variable {S X I : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X] [DecidableEq I]

def has (es : Edges I) (i j : I) := decide ((i,j) ∈ es)

@[simp] theorem has_iff (es : Edges I) (i j : I) : has es i j ↔ (i,j) ∈ es := by simp [has]

/-- Scan the table once. Only pairs leaving i trigger a second
    lookup, so sparse tables need fewer probes. -/
def bridge (old : Edges I) (i j : I) : Bool :=
  old.any fun p => decide (p.1 = i) && has old p.2 j

omit [DecidableEq S] [DecidableEq X] in
theorem bridge_iff (old : Edges I) (i j : I) :
    bridge old i j ↔ ∃ k, (i,k) ∈ old ∧ (k,j) ∈ old := by
  simp [bridge,Prod.exists]
  constructor
  · rintro ⟨a,b,m,rfl,h⟩; exact ⟨b,m,h⟩
  · rintro ⟨b,m,h⟩; exact ⟨i,b,m,rfl,h⟩

namespace Graph
variable (G : Graph rank X I) (D : Edges I)

/-- A local proof step on the old table. Iterate on the N² possible pairs.
    In the last test only *previously identified* parents are inspected. -/
def fire (old : Edges I) (e : I × I) : Bool :=
  let (i,j) := e
  decide (i = j) || has D i j || has old j i ||
    bridge old i j ||
    Gate.together (has old) (G.read i) (G.read j) ||
    old.any (fun p => Gate.descend i j (G.read p.1) (G.read p.2))

theorem fire_iff (old : Edges I) (i j : I) :
    G.fire D old (i,j) ↔ i = j ∨ (i,j) ∈ D ∨ (j,i) ∈ old ∨
      (∃ k, (i,k) ∈ old ∧ (k,j) ∈ old) ∨
      Gate.together (has old) (G.read i) (G.read j) ∨
      ∃ p ∈ old, Gate.descend i j (G.read p.1) (G.read p.2) := by
  simp [fire,bridge_iff,or_assoc]

def table : Edges I := G.space.pairs.close (G.fire D)

def Known (i j : I) := (i,j) ∈ G.table D

variable {G D} {i j k : I}

theorem add (h : G.fire D (G.table D) (i,j)) : G.Known D i j :=
  G.space.pairs.insert _ h

theorem reflexive (G : Graph rank X I) (D : Edges I) (i : I) : G.Known D i i :=
  add ((fire_iff ..).mpr (.inl rfl))

theorem premise (G : Graph rank X I) (h : (i,j) ∈ D) : G.Known D i j :=
  add ((fire_iff ..).mpr (.inr (.inl h)))

theorem Known.symm (h : G.Known D i j) : G.Known D j i :=
  add ((fire_iff ..).mpr (.inr (.inr (.inl h))))

theorem Known.trans (h : G.Known D i j) (t : G.Known D j k) : G.Known D i k :=
  add ((fire_iff ..).mpr (.inr (.inr (.inr (.inl ⟨_,h,t⟩)))))

theorem same_input {x : X} (hi : G.read i = .input x) (hj : G.read j = .input x) :
    G.Known D i j := by
  apply add
  rw [fire_iff,hi,hj]
  simp [Gate.together]

theorem congruence {f : S} {a b : Fin (rank f) → I}
    (hi : G.read i = .node f a) (hj : G.read j = .node f b)
    (sub : ∀ k, G.Known D (a k) (b k)) : G.Known D i j := by
  apply add
  rw [fire_iff,hi,hj]
  exact .inr (.inr (.inr (.inr (.inl ((Gate.together_nodes ..).mpr
    fun k => (has_iff ..).mpr (sub k))))))

theorem Known.decompose {f : S} {a b : Fin (rank f) → I}
    (h : G.Known D i j) (hi : G.read i = .node f a) (hj : G.read j = .node f b)
    (k : Fin (rank f)) : G.Known D (a k) (b k) := by
  apply add
  rw [fire_iff]
  refine .inr (.inr (.inr (.inr (.inr ⟨(i,j),h,?_⟩))))
  rw [hi,hj]
  exact Gate.descend_nodes ..

theorem Known.same (h : G.Known D i j) : G.Known D i = G.Known D j := by
  funext k
  exact propext ⟨h.symm.trans,h.trans⟩

theorem Model.forces {η : X → Tree rank} {v : I → Tree rank}
    (model : G.Model D η v) (h : G.Known D i j) : v i = v j := by
  have step (old : Edges I) (ih : Satisfied old v) (e : I × I) (fire : G.fire D old e) :
      v e.1 = v e.2 := by
    obtain ⟨a,b⟩ := e
    rcases (fire_iff ..).mp fire with rfl | d | sym | ⟨c,l,r⟩ | congr | ⟨p,m,down⟩
    · rfl
    · exact model.active _ d
    · exact (ih _ sym).symm
    · exact (ih _ l).trans (ih _ r)
    · change v a = v b
      rw [model.gates a,model.gates b]
      exact Gate.together_sound η (fun _ _ hit => ih _ ((has_iff ..).mp hit)) congr
    · exact Gate.descend_sound
        ((model.gates _).symm.trans ((ih _ m).trans (model.gates _))) down
  exact G.space.pairs.invariant (G.fire D) (fun e => v e.1 = v e.2) step (i,j) h

end Graph
end JCA.DAG
