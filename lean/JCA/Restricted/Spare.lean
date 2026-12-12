import JCA.Restricted.Semantics
import JCA.Programs.Executable

namespace JCA.Restricted.Spare
open Binary Binary.Problem Binary.Signature Pattern

variable {G I H X : Type} {L : Layout (G ⊕ I)} (R : Problem L H)

def raiseTerm (t : Source L H) : Source L (Option H) := t.sub (fun h => hole (some h))

/-- One more data variable, absent from every goal. The new variable
    still occurs under the marker of every unchecked slot. -/
def add : Problem L (Option H) :=
  { R with lhs := fun i => raiseTerm (R.lhs i), rhs := fun i => raiseTerm (R.rhs i) }

def index {R : Problem L H} (E : R.Index) : (add R).Index where
  goals := E.goals
  checks := E.checks
  data := ⟨none :: E.data.items.map some,by
    rintro (_|x)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,E.data.complete _,rfl⟩)⟩

theorem fill_raise (p : Source L H) (g : Option H → Ground L) :
    fill g (raiseTerm p) = fill (fun h => g (some h)) p := by
  induction p <;> simp_all [raiseTerm,sub,fill]

theorem encode_raise (p : Source L H) (g : Option H → Bin X) :
    encode L g (raiseTerm p) = encode L (fun h => g (some h)) p := by
  induction p <;> simp_all [raiseTerm,sub,encode]

theorem converts {i : I} {t u : Ground L} :
    (add R).Converts i t u ↔ R.Converts i t u := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl _
  | hyp j mem => exact .hyp j mem
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | node g _ ih => exact .node g ih

theorem solve (g : Option H → Ground L) :
    (add R).Solves g ↔ R.Solves (fun h => g (some h)) := by
  unfold Solves
  apply forall_congr'
  intro i
  rw [converts]
  simp only [add,fill_raise]

theorem solvable (base : Ground L) :
    (∃ d, (add R).Solves d) ↔ ∃ d, R.Solves d :=
  ⟨fun ⟨_,h⟩ => ⟨_,(solve R _).mp h⟩,fun ⟨d,h⟩ =>
    ⟨fun x => x.elim base d,(solve R _).mpr h⟩⟩

variable {R} {d : Option H → Raw}

def set (d : Option H → Raw) (t : T) (x : Option H) := x.elim (back t) (fun h => d (some h))

theorem tail {i : I} (u : (add R).Use i) (t : T) :
    u.tail (set d t) = u.tail d := by
  cases u with
  | hyp => rfl
  | last => rw [Use.tail,Use.tail]; simp only [add,encode_raise]; rfl

def adjust (C : (add R).Certificate d) (t : T) : (add R).Certificate (set d t) where
  data
    | none => one_back t
    | some h => C.data (some h)
  body := C.body
  single := C.single
  checked i := by
    rw [C.checked i]
    simp only [add,encode_raise]
    rfl
  erased i θ h := C.erased i θ (fun u => by rw [h u,tail])

end JCA.Restricted.Spare
