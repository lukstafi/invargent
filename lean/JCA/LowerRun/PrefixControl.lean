import JCA.LowerRun.Eliminate
import JCA.LowerRun.Controls

namespace JCA.LowerRun.Controls

/-- A single conclusion pins the only coordinate to the constant.
    Vary whether that coordinate is universally quantified. -/
def D (_ : Unit) : Constraint rank (Fin 1) := []
def C (_ : Unit) : Constraint rank (Fin 1) := [⟨.hole 0,Pattern.lift sig.base⟩]

def erased (u : Bool) :=
  Eliminate.execute sig (fun _ => u = true) mono alphabet [()] D C left right

theorem input_iff (u : Bool) : HasPrefixAnswer (fun _ => u = true) D C ↔ u = false := by
  cases u with
  | false =>
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    rw [prefix_patterns _ ⟨sig.base,sig.a,sig.g.val,sig.diff⟩]
    refine ⟨Unit,fun _ => Pattern.lift sig.base,by simp [Fresh],fun _ =>
      ⟨⟨fun _ => sig.base,⟨fun _ => sig.base,by simp⟩,by simp [D,Holds]⟩,?_⟩⟩
    rintro v ⟨θ,h⟩ _
    simp [C,Holds,Pattern.eval,h]
  | true =>
    refine ⟨?_,fun eq => by contradiction⟩
    rintro ⟨B,E,valid,ok⟩
    obtain ⟨play,legal,holds⟩ := valid (fun _ => sig.base)
    let t : Fin 1 → Tree rank := fun _ => sig.tip
    have eq := (ok ()).2 (play t) ⟨_,holds t⟩ (by simp [D,Holds])
    have marker : play t 0 = sig.tip := legal.1 t 0 rfl
    simp [C,Holds,Pattern.eval,marker] at eq
    exact (sig.distinct eq.symm).elim

theorem erased_iff (u : Bool) : HasAnswer (erased u).1.D (erased u).1.C ↔ u = false :=
  (Eliminate.many sig (fun _ => u = true) mono alphabet [()] D C left right cover
    (fun _ => by simp) (by decide)).2.2.trans (input_iff u)

def report (u : Bool) :=
  let out := erased u
  (out.1.n,out.1.rows.size,out.1.footprint alphabet,out.2)

end JCA.LowerRun.Controls
