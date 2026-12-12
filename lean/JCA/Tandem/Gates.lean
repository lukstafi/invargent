import JCA.Tandem.Example
import JCA.Words.System
import JCA.Words.Written

namespace JCA.Tandem
open Words Pattern
variable {S : Type} {rank : S → Nat} {m k : Nat}

abbrev Tests (rank : S → Nat) (m k : Nat) := Fin k → Gate (Letter rank) (Fin m)

def datum (k : Nat) (x : Fin m) : Pattern rank (Place (m+k)) :=
  hole (z (Fin.castAdd k x))

variable (s : Signature rank)

/-- One slot per word name and another per gate. At a product gate,
    copy the first factor, supply the second, read the result.
    At all other gates the extra word is empty. -/
def draw (j : Fin k) : Gate (Letter rank) (Fin m) → Constraint rank (Place (m+k))
  | .product x u v =>
      [⟨.hole (z (Fin.natAdd m j)),datum k x⟩,
       ⟨.hole (h (Fin.natAdd m j)),datum k u⟩,
       ⟨.hole (y (Fin.natAdd m j)),datum k v⟩]
  | .unit x => [⟨.hole (z (Fin.natAdd m j)),lift s.base⟩,⟨datum k x,lift s.base⟩]
  | .letter a x u =>
      [⟨.hole (z (Fin.natAdd m j)),lift s.base⟩,⟨step a (datum k x),datum k u⟩]
  | .copy x u => [⟨.hole (z (Fin.natAdd m j)),lift s.base⟩,⟨datum k x,datum k u⟩]

def extra (σ : Fin m → List (Letter rank)) : Gate (Letter rank) (Fin m) → List (Letter rank)
  | .product x _ _ => σ x
  | _ => []

def feed (σ : Fin m → List (Letter rank)) : Gate (Letter rank) (Fin m) → Tree rank
  | .product _ u _ => applyWord (σ u) s.base
  | _ => s.base

def row (gs : Tests rank m k) :=
  (LowerRun.indices k).flatMap (fun j => draw s j (gs j))

def first (k : Nat) (w : Fin (m+k) → List (Letter rank)) (x : Fin m) := w (Fin.castAdd k x)

def words (gs : Tests rank m k) (σ : Fin m → List (Letter rank)) :
    Fin (m+k) → List (Letter rank) :=
  Fin.addCases σ (fun j => extra σ (gs j))

def values (gs : Tests rank m k) (σ : Fin m → List (Letter rank)) :
    Fin (m+k) → Tree rank :=
  Fin.addCases (fun _ => s.base) (fun j => feed s σ (gs j))

theorem draw_read (w : Fin (m+k) → List (Letter rank)) (v : Fin (m+k) → Tree rank)
    (j : Fin k) (g : Gate (Letter rank) (Fin m))
    (ok : Holds (draw s j g) (point s w v)) :
    g.Holds (first k w) ∧ w (Fin.natAdd m j) = extra (first k w) g := by
  cases g <;> simp [draw,datum,Holds,point,Pattern.eval,Gate.Holds,extra,first] at ok ⊢
  · exact ⟨right_cancel s.base (v := []) ok.2,right_cancel s.base (v := []) ok.1⟩
  · exact ⟨right_cancel s.base (u := _ :: _) ok.2,right_cancel s.base (v := []) ok.1⟩
  · obtain ⟨a,b,c⟩ := ok
    have eq := right_cancel s.base a
    rw [b,eq,← apply_append] at c
    exact ⟨right_cancel s.base c,eq⟩
  · exact ⟨right_cancel s.base ok.2,right_cancel s.base (v := []) ok.1⟩

theorem draw_write (gs : Tests rank m k) (σ : Fin m → List (Letter rank))
    (j : Fin k) (ok : (gs j).Holds σ) :
    Holds (draw s j (gs j)) (point s (words gs σ) (values s gs σ)) := by
  cases eq : gs j <;>
    simp [eq,draw,datum,Holds,point,Pattern.eval,Gate.Holds,words,values,extra,feed,
      Fin.addCases_left,Fin.addCases_right] at ok ⊢ <;>
    simp [← ok,apply_append,applyWord]
  rw [ok]; rfl

end JCA.Tandem

namespace JCA.Tandem
open Words
variable {S : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (gs : Tests rank m k)

theorem row_iff (v) :
    Holds (row s gs) v ↔ ∀ j, Holds (draw s j (gs j)) v := by
  simp only [row,Holds,List.forall_mem_flatMap,LowerRun.covered,forall_const]

theorem correspondence (w) :
    Fits s w (row s gs) ↔ ∃ σ, (∀ j, (gs j).Holds σ) ∧ w = words gs σ := by
  constructor
  · rintro ⟨v,ok⟩
    have obs (j) := draw_read s w v j (gs j) ((row_iff ..).mp ok j)
    refine ⟨first k w,fun j => (obs j).1,?_⟩
    funext i
    induction i using Fin.addCases with
    | left x => simp [words,first,Fin.addCases_left]
    | right j => simpa only [words,Fin.addCases_right] using (obs j).2
  · rintro ⟨σ,good,rfl⟩
    exact ⟨values s gs σ,(row_iff ..).mpr (fun j => draw_write s gs σ j (good j))⟩

variable (mono : Monadic.Mono rank)
include mono

theorem solutions (R) :
    Solution s (row s gs) R ↔ ∃ σ, (∀ j, (gs j).Holds σ) ∧ R = family s (words gs σ) := by
  rw [classify s mono]
  constructor
  · rintro ⟨w,valid,rfl⟩
    obtain ⟨σ,ok,rfl⟩ := (correspondence ..).mp valid
    exact ⟨σ,ok,rfl⟩
  · rintro ⟨σ,ok,rfl⟩
    exact ⟨_,(correspondence ..).mpr ⟨σ,ok,rfl⟩,rfl⟩

theorem gates_iff (ls : List (Gate (Letter rank) (Fin m))) :
    HasPrefixAnswer input (D (row s ls.get)) (C s (m+ls.length)) ↔ Gate.Feasible ls := by
  rw [Tandem.exact s mono]
  simp only [correspondence,Gate.Feasible,Gate.All]
  constructor
  · rintro ⟨_,σ,ok,_⟩
    refine ⟨σ,fun g h => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
    exact ok j
  · rintro ⟨σ,h⟩
    exact ⟨_,σ,fun i => h _ (List.get_mem ..),rfl⟩

end JCA.Tandem
