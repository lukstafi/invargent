import JCA.FixedSamples.Counting

namespace JCA.FixedSamples
open Programs LinearExamples Pattern Constants

variable {S X : Type} {rank : S → Nat} {m n : Nat}

def Separates (code : X → Fin m → S) (a : S) :=
  (∀ x, code x ≠ fun _ => a) ∧ ∀ x y, x ≠ y → code x ≠ code y

section
variable [DecidableEq S]
attribute [local instance] tupleEq

def words (ss : Roster S) (m : Nat) (a : S) :=
  (tuples (space ss) m).list.erase (fun _ => a)

theorem words_size (ss : Roster S) (m : Nat) (a : S) :
    (words ss m a).length = ss.items.length ^ m - 1 := by
  rw [words,List.length_erase_of_mem ((tuples (space ss) m).complete _),tuple_size]
  rfl

def encode (ss : Roster S) (a : S) (bound : n+1 ≤ ss.items.length ^ m) :
    Fin n → Fin m → S :=
  fun i => (words ss m a).get (i.castLE (by rw [words_size]; omega))

theorem separates (ss : Roster S) (a : S) (bound : n+1 ≤ ss.items.length ^ m) :
    Separates (encode ss a bound) a := by
  have nd : (tuples (space ss) m).list.Nodup :=
    distinct_tuples _ (fun _ => ss.unique)
  have good : (words ss m a).Nodup := nd.erase _
  constructor
  · intro x bad
    have mem : encode ss a bound x ∈ words ss m a := List.get_mem ..
    rw [bad] at mem
    exact nd.not_mem_erase mem
  · intro x y ne same
    have len : n ≤ (words ss m a).length := by rw [words_size]; omega
    have apart := List.pairwise_iff_getElem.mp good
    rcases Nat.lt_trichotomy x.val y.val with lt | eq | gt
    · exact apart _ _ (x.castLE len).isLt (y.castLE len).isLt lt same
    · exact ne (Fin.ext eq)
    · exact apart _ _ (y.castLE len).isLt (x.castLE len).isLt gt same.symm

end

variable (only : ∀ s, rank s = 0) (a : Tree rank) (code : X → Fin m → S)

def sample (i : Fin m) (x : X) : Pattern rank Empty :=
  lift (atom (code x i) (only _))

def examples : Samples rank X Empty := List.ofFn (sample only code)

theorem sample_input {g : X → Tree rank} {i : Fin m} (hit : inst (sample only code i) g)
    (x : X) : label (g x) = code x i := by
  obtain ⟨_,eq⟩ := hit
  rw [eq,sample,eval_lift,label_atom]

theorem forces (sep : Separates code (label a)) :
    Requires [] [] (fixed a :: examples only code) id a := by
  intro H E _ cover
  have witness (i : Fin m) := cover (sample only code i)
    (.tail _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  constructor
  · intro x
    apply Classical.byContradiction
    intro no
    apply sep.1 x
    funext i
    obtain ⟨g,mem,hit⟩ := witness i
    have eq : g x = a := Classical.byContradiction fun ne => no ⟨g,mem,ne⟩
    exact (sample_input only code hit x).symm.trans (congrArg label eq)
  · intro x y ne
    apply Classical.byContradiction
    intro no
    apply sep.2 x y ne
    funext i
    obtain ⟨g,mem,hit⟩ := witness i
    have eq : g x = g y := Classical.byContradiction fun ne => no ⟨g,mem,ne⟩
    rw [← sample_input only code hit x,← sample_input only code hit y,eq]

end JCA.FixedSamples
