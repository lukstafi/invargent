import InvarGenT.Symbolic.Language

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

structure Query (L : Language) where
  universal : List Name
  premises : List L.Atom
  goal : Form L

/-- Free names in an obligation are also universally closed. A proposed
    counterexample must provide values for all names at once. -/
def Query.Valid (w : L.World) (q : Query L) :=
  ∀ ρ, atoms w ρ q.premises → Holds w ρ q.goal

structure Batch (L : Language) where
  leaves : List L.Atom
  rest : List (Query L)

def Batch.emit (univ : List Name) (pre : List L.Atom) (b : Batch L) : List (Query L) :=
  if b.leaves.isEmpty then b.rest
  else ⟨univ,pre,conj (b.leaves.map Form.atom)⟩ :: b.rest

def Batch.combine (b c : Batch L) : Batch L := ⟨b.leaves ++ c.leaves,b.rest ++ c.rest⟩

/-- Collect the atoms at one level into one query. Premises and
    universal binders start a new level. Existentials stay intact. -/
def splitAt (univ : List Name) (pre : List L.Atom) : Form L → Batch L
  | .top => ⟨[],[]⟩
  | .atom a => ⟨[a],[]⟩
  | .and p q => (splitAt univ pre p).combine (splitAt univ pre q)
  | .imp ps p => ⟨[],(splitAt univ (pre ++ ps) p).emit univ (pre ++ ps)⟩
  | .all xs p => ⟨[],(splitAt (univ ++ xs) pre p).emit (univ ++ xs) pre⟩
  | .ex xs p => ⟨[],[⟨univ,pre,.ex xs p⟩]⟩
  | .satEx xs p => ⟨[],[⟨univ,pre,.satEx xs p⟩]⟩

def split (p : Form L) := (splitAt [] [] p).emit [] []

/-- A universal name moved past a premise must not shadow a name it
    reads. The checker chooses globally fresh names, which suffices. -/
def Safe (pre : List L.Atom) : Form L → Prop
  | .and p q => Safe pre p ∧ Safe pre q
  | .imp ps p => Safe (pre ++ ps) p
  | .all xs p => (∀ x ∈ pre.flatMap L.reads, x ∉ xs) ∧ Safe pre p
  | _ => True

def Valid (w : L.World) (pre : List L.Atom) (f : Form L) :=
  ∀ ρ, atoms w ρ pre → Holds w ρ f

def ValidList (w : L.World) (qs : List (Query L)) := ∀ q ∈ qs, Query.Valid w q

theorem emit_iff (w : L.World) (univ : List Name) (pre : List L.Atom) (b : Batch L) :
    ValidList w (b.emit univ pre) ↔
      (∀ ρ, atoms w ρ pre → atoms w ρ b.leaves) ∧ ValidList w b.rest := by
  unfold Batch.emit
  split
  · rename_i h
    have eq := List.isEmpty_iff.mp h
    simp [eq,atoms]
  · simp [ValidList,Query.Valid,atoms]

theorem combine_iff (w : L.World) (us : List Name) (pre : List L.Atom) (a b : Batch L) :
    ValidList w ((a.combine b).emit us pre) ↔
      ValidList w (a.emit us pre) ∧ ValidList w (b.emit us pre) := by
  rw [emit_iff,emit_iff,emit_iff]
  simp only [Batch.combine,atoms,ValidList,List.forall_mem_append,forall_and]
  exact and_and_and_comm

theorem split_at_iff (w : L.World) {pre : List L.Atom} (univ : List Name)
    {p : Form L} (ok : Safe pre p) :
    ValidList w ((splitAt univ pre p).emit univ pre) ↔ Valid w pre p := by
  induction p generalizing univ pre with
  | top => simp [ValidList,Valid,splitAt,Batch.emit]
  | atom a => rw [splitAt,emit_iff]; simp [Valid,ValidList,atoms]
  | and p q ih jh =>
    rw [splitAt,combine_iff,ih _ ok.1,jh _ ok.2]
    simp [Valid,forall_and]
  | imp ps p ih =>
    change ValidList w ((splitAt univ (pre ++ ps) p).emit univ (pre ++ ps)) ↔ _
    rw [ih _ ok]
    simp only [Valid,atoms,holds_imp,List.forall_mem_append,and_imp]
  | all xs p ih =>
    change ValidList w ((splitAt (univ ++ xs) pre p).emit (univ ++ xs) pre) ↔ _
    rw [ih _ ok.2]
    constructor
    · intro valid ρ ctx τ
      apply valid
      exact (agree_atoms w (fun x h => (write_out _ _ (ok.1 x h)).symm)).mp ctx
    · intro valid ρ ctx
      have h := (holds_all ..).mp (valid ρ ctx) ρ
      rwa [write_id] at h
  | ex | satEx => simp [splitAt,Batch.emit,ValidList,Query.Valid,Valid,atoms]

theorem split_iff (w : L.World) {p : Form L} (ok : Safe [] p) :
    ValidList w (split p) ↔ ∀ ρ, Holds w ρ p := by
  rw [split,split_at_iff w [] ok]
  simp [Valid,atoms]

end InvarGenT.Symbolic
