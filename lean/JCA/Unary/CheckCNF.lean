import JCA.Unary.Guarded

namespace JCA.Unary.CNF
open Words.ThreeSAT
variable {V : Type}

def accepts (v : V → Bool) (cs : Formula V) :=
  cs.all fun c => (v c.1.1 == c.1.2) || (v c.2.1.1 == c.2.1.2) || (v c.2.2.1 == c.2.2.2)

theorem accepts_iff (v : V → Bool) (cs : Formula V) : accepts v cs ↔ Models v cs := by
  simp only [accepts,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,Models,SatAt,TrueAt,or_assoc]

def tape (n : Nat) (v : Nat → Bool) := (List.range n).map v

def lookup (bs : List Bool) (i : Nat) := bs[i]?.getD false

theorem lookup_tape {i n : Nat} (h : i < n) (v : Nat → Bool) : lookup (tape n v) i = v i := by
  simp [lookup,tape,List.getElem?_range h]

/-- Check a table with one bit per literal position. Repeated identifiers
    refer to the bit at the first occurrence of the variable. -/
def check (cs : Formula Nat) (bs : List Bool) :=
  (bs.length == 3 * cs.length) && accepts (lookup bs) cs

theorem check_iff (cs : Formula Nat) (bs : List Bool) :
    check cs bs ↔ bs.length = 3 * cs.length ∧ Models (lookup bs) cs := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,accepts_iff]

theorem exact {cs : Formula Nat} (h : Within (3 * cs.length) cs) :
    Words.ThreeSAT.Sat cs ↔ ∃ bs, bs.length = 3 * cs.length ∧ check cs bs := by
  constructor
  · rintro ⟨v,ok⟩
    have len : (tape (3 * cs.length) v).length = 3 * cs.length := by simp [tape]
    refine ⟨_,len,(check_iff _ _).mpr ⟨len,fun c m => ?_⟩⟩
    obtain ⟨a,b,d⟩ := h c m
    simpa only [SatAt,TrueAt,lookup_tape a,lookup_tape b,lookup_tape d] using ok c m
  · rintro ⟨bs,_,ok⟩
    exact ⟨_,((check_iff _ _).mp ok).2⟩

end JCA.Unary.CNF

namespace JCA.Unary.Guarded
variable {A X B : Type} [Subsingleton A] [DecidableEq X] [DecidableEq B]
variable (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X)

theorem check_iff : (∃ σ v, Words.Guarded σ v cs gs es) ↔
    ∃ bs, bs.length = 3 * cost cs gs es ∧ CNF.check (compile cs gs es) bs := by
  rw [← compile_iff,← compile_size]
  exact CNF.exact (cs := compile cs gs es) (by rw [compile_size]; exact compile_bound cs gs es)

theorem check_sound {bs : List Bool} (ok : CNF.check (compile cs gs es) bs) :
    let output := extract cs gs es (CNF.lookup bs)
    Words.Guarded output.1 output.2 cs gs es :=
  extract_solves cs gs es ((CNF.check_iff _ _).mp ok).2

end JCA.Unary.Guarded
