import JCA.Tandem.Probe

namespace JCA.Tandem.Growth
open Words Pattern
variable {S H X : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (mono : Monadic.Mono rank)

def code (i : Fin n) := n + i.val

theorem mark (i j : Fin n) (eq : code i = code j) : i = j := by
  unfold code at eq
  omega

variable {e : Constraint rank (Place n)}

theorem restore {w} (fits : Fits s w e) (d : Fin n → Nat)
    (comm : ∀ i, w i ++ tag s d i = tag s d i ++ w i) :
    HasAnswer (pre s d e) (post s d) := by
  have pres := graph_presents LowerRun.covered (model s w id)
  refine ⟨_,graph (LowerRun.indices _) (model s w id),?_⟩
  rw [pres.eq,realize s w (p := id) (fun _ _ h => h)]
  exact accepts s d fits comm

include mono in
theorem recover (ok : HasAnswer (pre s code e) (post s code)) : ∃ w, Fits s w e := by
  obtain ⟨B,E,ok⟩ := ok
  obtain ⟨_,sat,_⟩ := (ok none).1
  obtain ⟨P,pres⟩ := presents_of_sat sat
  rw [pres.eq] at ok
  obtain ⟨p,hp,t⟩ := probe s code (fun i => by unfold code; omega)
    (fun i j k => by unfold code; omega) ok
  have slot (i) : ∃ w, P (y i) = spell w (.hole (p i)) ∧
      P (z i) = lift (applyWord w s.base) := by
    obtain ⟨j,w,eq,a,b⟩ := t.read mono i
    rw [← mark _ _ eq] at a
    exact ⟨w,a,b⟩
  obtain ⟨w,hw⟩ := Classical.skolem.mp slot
  obtain ⟨g,⟨θ,eq⟩,h⟩ := (ok (some true)).1
  have val : family s w g := by
    intro i
    simp only [eq,(hw i).1,(hw i).2,hp,eval_lift,eval_spell,Pattern.eval,and_self]
  obtain ⟨v,rfl⟩ := (all_points ..).mp val
  exact ⟨w,v,h⟩

variable [Subsingleton (Letter rank)]
include mono

theorem plain :
    HasAnswer (pre s code e) (post s code) ↔ HasPrefixAnswer input (D e) (C s n) := by
  rw [Tandem.exact s mono]
  refine ⟨recover s mono,?_⟩
  rintro ⟨w,ok⟩
  exact restore s ok code fun i =>
    List.ext_getElem (by simp [Nat.add_comm]) (fun _ _ _ => Subsingleton.elim _ _)

theorem words_iff [DecidableEq X] (es : System (Letter rank) X) :
    let p := compile s (number es)
    HasAnswer (pre s code p.sample) (post s code) ↔ Solvable es := by
  intro p
  rw [plain s mono,← packet_iff]
  exact arbitrary s mono es

theorem three_sat [DecidableEq X] (cs : ThreeSAT.Formula X) :
    let p := compile s (number (ThreeSAT.encode s.g cs))
    HasAnswer (pre s code p.sample) (post s code) ↔ ThreeSAT.Sat cs :=
  (words_iff s mono _).trans (ThreeSAT.word_reduction _ _)

end JCA.Tandem.Growth
