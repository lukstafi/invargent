import JCA.Repeated.Reduction

/- Two encodings of the same second call in quantified JCA. In one the
   result equality is a premise, so the second conclusion is empty. -/
namespace JCA.Repeated
open Pattern LinearExamples Certificate

variable {S : Type} {r : S → Nat} {h p : Nat}

def pins (h : Nat) (right : Fin p → Tree r) : Constraint r (Names h p) :=
  (names p).map fun i => ⟨hole (inputAt h i),lift (right i)⟩

def link (h p : Nat) : Constraint r (Names h p) :=
  [⟨hole (outputAt h p),hole (savedAt h p)⟩]

theorem pins_iff (right : Fin p → Tree r) (g : Names h p → Tree r) :
    Holds (pins h right) g ↔ ∀ i, g (inputAt h i) = right i := by
  simp [pins,Holds,eval]

theorem link_iff (g : Names h p → Tree r) :
    Holds (link h p) g ↔ g (outputAt h p) = g (savedAt h p) := by
  simp [link,Holds,eval]

theorem as_equations (right : Fin p → Tree r) (g : Names h p → Tree r) :
    Holds (pins h right ++ link h p) g ↔ inst (sample h right) g := by
  rw [sample_iff,← pins_iff,← link_iff]
  simp only [Holds,List.forall_mem_append]

def branches {X : Type} (a b : X) : Bool → X
  | false => a
  | true => b

variable (U' : Names h p → Prop) (D C : Constraint r (Names h p))
    (right : Fin p → Tree r)

/-- Consistency of the second premise is exactly coverage. This part
    holds for any prefix and does not require two distinct ground terms. -/
theorem top_iff :
    HasPrefixAnswer U' (branches D (pins h right ++ link h p)) (branches C []) ↔
    Prefix U' D C [sample h right] := by
  constructor
  · rintro ⟨H,E,v,rows⟩
    refine ⟨H,E,v,fun _ => rows false,?_⟩
    intro e mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨g,sat,hit⟩ := (rows true).1
    exact ⟨g,sat,(as_equations _ _).mp hit⟩
  · rintro ⟨H,E,v,ord,ex⟩
    refine ⟨H,E,v,?_⟩
    rintro (_|_)
    · exact ord ()
    · obtain ⟨g,sat,hit⟩ := ex _ (.head _)
      exact ⟨⟨g,sat,(as_equations _ _).mpr hit⟩,fun _ _ _ _ no => nomatch no⟩

namespace Request

variable (Q : Request r h p)

/-- Putting the equality in the conclusion works too. In this direction
    the synthesized answer must meet it at *every* active second input. -/
theorem two_iff (A : Alphabet r) :
    HasPrefixAnswer (U h p) (branches Q.premise (pins h Q.right))
      (branches Q.conclusion (link h p)) ↔ Q.Solvable := by
  rw [prefix_patterns _ A]
  constructor
  · rintro ⟨X,P,fresh,rows⟩
    obtain ⟨g,sat,pre⟩ := (rows true).1
    have post := (rows true).2 g sat pre
    exact Q.extract fresh (fun _ => rows false)
      ⟨g,sat,(sample_iff _ _).mpr ⟨(pins_iff _ _).mp pre,(link_iff _).mp post⟩⟩
  · rintro ⟨d,z,b,left,right⟩
    refine ⟨_,_,scope d z b,?_⟩
    rintro (_|_)
    · exact ordinary left ()
    · constructor
      · refine ⟨_,instance_at d z b Q.right,(pins_iff _ _).mpr ?_⟩
        simp [atInputs,tuple,inputAt,eval]
      · rintro g ⟨σ,eq⟩ pre
        have inputs := (pins_iff _ _).mp pre
        have same : σ = Q.right := by
          funext i
          simpa [eq,tuple,inputAt] using inputs i
        apply (link_iff _).mpr
        simpa [eq,tuple,outputAt,savedAt,same] using right

end Request

namespace Rules
open Binary Branching

variable {G : Type} {L : Layout (G ⊕ Unit)} {k : Nat}
  (R : Rules L k) (P : Padding r) (s t : Source L (Fin h))

theorem top_reduction :
    HasPrefixAnswer (U h (k+k+1))
      (branches (R.row P s t).premise (pins h (R.arguments P) ++ link h (k+k+1)))
      (branches (R.row P s t).conclusion []) ↔ R.Possible s t :=
  (top_iff _ _ _ _).trans (R.reduction P s t)

theorem two_reduction :
    HasPrefixAnswer (U h (k+k+1))
      (branches (R.row P s t).premise (pins h (R.arguments P)))
      (branches (R.row P s t).conclusion (link h (k+k+1))) ↔ R.Possible s t :=
  ((R.row P s t).two_iff P.alphabet).trans
    ((Request.pad_iff P _).trans ((R.request_iff s t).trans (R.encoded_iff s t)))

end Rules
end JCA.Repeated
