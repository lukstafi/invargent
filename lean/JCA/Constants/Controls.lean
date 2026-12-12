import JCA.Constants.Examples
import JCA.Constants.Principal

namespace JCA.Constants.Examples
open Pattern Colouring

def leftLight (_ : Unit) : Constraint rank (Fin 2) := [pin K.light 0]

/- For x = y ⇒ x = a, fixing either x or y to a suffices. Fixing
   both yields the third answer, below the other two. -/
example : (accepted only letters (fun _ => False) [()] equal leftLight).length = 3 := by decide

example : (maxima only letters (fun _ => False) [()] equal leftLight).length = 2 := by decide

example : (above only letters (fun _ => False) [()] equal leftLight
    (fun _ => lift K.light)).length = 2 := by decide

example : (above only letters (fun _ => False) [()] equal leftLight
    (fun _ => lift K.dark)).length = 0 := by decide

example : ((shortest only letters (fun _ => False) [()] equal leftLight).map
    (fun P => (emit P).length)) = some 1 := by decide

theorem solvable : HasPrefixAnswer (fun _ => False) equal leftLight :=
  (shortest_iff only letters _ [()] _ _ full (by simp) K.alphabet).mp (by decide)

theorem not_principal : ¬ ∃ R, Principal (fun _ => False) equal leftLight R := by
  rw [← greatest_iff only letters _ [()] _ _ full (by simp) K.alphabet]
  decide

-- Universal x precludes fixing x, leaving y = a as the greatest answer.
theorem principal : ∃ R, Principal (fun i => i = 0) equal leftLight R :=
  (greatest_iff only letters _ [()] _ _ full (by simp) K.alphabet).mp (by decide)

example : (greatest only letters (fun i => i = 0) [()] equal leftLight).map
    List.length = some 1 := by decide

def isolated : Graph 1 0 := ⟨Fin.elim0,Fin.elim0⟩

-- A free palette admits aliases and pins. A universal palette admits
-- only the two maximal relations, one for each labelled colouring.
example : (accepted only letters (fun _ => False) (rows 0)
    (K.D isolated 2) (K.C 2 1)).length = 5 := by decide

example : (maxima only letters (fun _ => False) (rows 0)
    (K.D isolated 2) (K.C 2 1)).length = 2 := by decide

example : (accepted only letters (fun i => i.val < 2) (rows 0)
    (K.D isolated 2) (K.C 2 1)).length = 2 := by decide

end JCA.Constants.Examples
