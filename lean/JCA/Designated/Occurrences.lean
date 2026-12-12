import JCA.Designated.Spine
import JCA.Designated.Layout
import JCA.Designated.Permission

namespace JCA.Designated.Binary
open Pattern Certificate Clauses

variable {m q p : Nat}

abbrev Occ (m q : Nat) := Fin q × Literal m
abbrev Table (m q p : Nat) := Fin p → Occ m q

def occurrences (F : Formula m q) :=
  (names q).flatMap fun j => (F j).map fun l => (j,l)

def entry (F : Formula m q) : Table m q (occurrences F).length :=
  fun i => (occurrences F).get i

def Covers (F : Formula m q) (o : Table m q p) :=
  ∀ j l, l ∈ F j ↔ ∃ i, o i = (j,l)

theorem covers (F : Formula m q) : Covers F (entry F) := by
  intro j l
  have iff : l ∈ F j ↔ (j,l) ∈ occurrences F := by simp [occurrences]
  rw [iff,List.mem_iff_get]
  rfl

abbrev size (m p : Nat) := m+2+p

def k (m p : Nat) : Fin (size m p) := ⟨m,by unfold size; omega⟩
def tag (m p : Nat) : Fin (size m p) := ⟨m+1,by unfold size; omega⟩
def data (p : Nat) (i : Fin m) : Fin (size m p) := ⟨i.val,by unfold size; omega⟩
def port (m : Nat) (i : Fin p) : Fin (size m p) := ⟨m+2+i.val,by unfold size; omega⟩

theorem data_inj {i j : Fin m} (e : data p i = data p j) : i = j := by
  simpa [data,Fin.ext_iff] using e

theorem port_inj {i j : Fin p} (e : port m i = port m j) : i = j := by
  simpa [port,Fin.ext_iff] using e

theorem data_k (p) (i : Fin m) : data p i < k m p := i.isLt
theorem k_tag (m p) : k m p < tag m p := Nat.lt_succ_self m
theorem tag_port (m) (i : Fin p) : tag m p < port m i := by
  simp [tag,port]
  omega

theorem later (x : Fin (size m p)) (h : tag m p < x) : ∃ i : Fin p, port m i = x := by
  refine ⟨⟨x.val - (m+2),?_⟩,?_⟩
  · simp only [tag,Fin.lt_def] at h
    have := x.isLt
    unfold size at this
    omega
  · simp only [tag,Fin.lt_def] at h
    rw [port,Fin.ext_iff]
    simp only
    omega

/-- In the strict variant k is existential. In the reflexive variant
    it is universal in the same block as the input. -/
abbrev U (m p : Nat) (rigid : Bool) : Mask (size m p) :=
  fun x => x = tag m p ∨ (rigid ∧ x = k m p)
abbrev K (m p : Nat) : Mask (size m p) := fun x => x = k m p
abbrev read (m p : Nat) : Comparison (size m p) := fun _ j => j ≠ tag m p

variable (o : Table m q p)

def rhs (i : Fin p) :=
  cell (hole (tag m p)) (fun x => hole (data p x)) (o i).1 (o i).2

def matrix : System rank (size m p) :=
  ⟨hole (k m p),seq (goal (hole (tag m p))) (names q)⟩ ::
    (names p).map fun i => ⟨hole (port m i),rhs o i⟩

theorem rhs_occ (i : Fin p) (x) (h : occurs x (rhs o i)) :
    x = tag m p ∨ x = data p (o i).2.1 := by
  cases e : (o i).2.2 <;> simpa [rhs,cell,payload,e,occurs] using h

theorem main_occ (x : Fin (size m p))
    (h : occurs x (seq (goal (hole (tag m p))) (names q))) : x = tag m p := by
  obtain ⟨j,occ⟩ := seq_occ h
  simpa [goal,occurs] using occ

end JCA.Designated.Binary
