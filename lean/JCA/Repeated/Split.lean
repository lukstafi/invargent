import JCA.Repeated.Branches

/- Split off the last occurrence of the repeated blank. Every instance
   of this family is now positive. -/
namespace JCA.Repeated
open Pattern LinearExamples Certificate

variable {S : Type} {r : S → Nat} {h p : Nat}

def splitSample (h : Nat) (right : Fin p → Tree r) (v : Names h p) :
    Pattern r (Names h p) :=
  match unpack v with
  | .input j => lift (right j)
  | _ => hole v

def identify (v : Names h p) : Option (Fin h) :=
  match unpack v with
  | .data i => some i
  | _ => none

theorem identify_only (right : Fin p → Tree r) (x : Names h p) :
    (splitSample h right x).sub (fun i => hole (identify i)) = sample h right x := by
  apply by_coord x
  intro c
  cases c <;> simp [splitSample,identify,sub,sample]

theorem split_iff (right : Fin p → Tree r) (g : Names h p → Tree r) :
    inst (splitSample h right) g ↔ Holds (pins h right) g := by
  rw [pins_iff]
  constructor
  · rintro ⟨ρ,eq⟩ i
    rw [eq]; simp [splitSample,inputAt]
  · intro ok
    refine ⟨g,?_⟩
    intro x
    apply by_coord x
    intro c
    cases c with
    | input i => simpa [splitSample] using ok i
    | _ => simp [splitSample,eval]

theorem split_linear (h : Nat) (right : Fin p → Tree r) :
    Restricted.Linear (names (h+p+2)) (splitSample h right) := by
  have vars (x : Names h p) :
      (splitSample h right x).vars = [x] ∨ (splitSample h right x).vars = [] := by
    apply by_coord x
    intro c
    cases c with
    | input j =>
      exact .inr (List.eq_nil_iff_forall_not_mem.mpr fun v => by simp [splitSample])
    | _ => simp [splitSample,Pattern.vars]
  have linear (xs : List (Names h p)) (nd : xs.Nodup) :
      Restricted.Linear xs (splitSample h right) := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
      rw [Restricted.Linear,List.flatMap_cons]
      rcases vars x with eq|eq
      · rw [eq,List.singleton_append,List.nodup_cons]
        refine ⟨?_,ih tail⟩
        intro mem
        obtain ⟨y,m,e⟩ := List.mem_flatMap.mp mem
        rcases vars y with same|same
        · rw [same] at e
          exact ne ((List.mem_singleton.mp e).symm ▸ m)
        · rw [same] at e; contradiction
      · rw [eq,List.nil_append]
        exact ih tail
  exact linear _ (coords _).unique

/-- Prefix validity alone guarantees this example, regardless of the
    first branch. It supplies every ground tuple of universal inputs. -/
theorem automatic {B : Type} {E : Constraint r (Names h p ⊕ B)}
    (A : Alphabet r) (valid : Valid (U h p) E) (right : Fin p → Tree r) :
    LinearExamples.Covers [splitSample h right] (projects E) := by
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨play,legal,win⟩ := valid (fun _ => A.base)
  let x (v : Names h p) := match unpack v with
    | .input i => right i
    | _ => A.base
  refine ⟨play x,⟨_,win x⟩,(split_iff _ _).mpr ((pins_iff _ _).mpr ?_)⟩
  intro i
  rw [inputAt,legal.1 x _ (u_input i)]
  simp [x]

theorem split_success (A : Alphabet r) (Q : Request r h p) :
    Prefix (U h p) Q.premise Q.conclusion [splitSample h Q.right] := by
  let d := fun _ : Fin h => A.base
  let b : Pattern r (Fin p) := lift (Q.result d A.base)
  have valid := presentation_valid _ _ (scope d A.base b)
  refine ⟨_,_,valid,?_,automatic A valid _⟩
  rw [(presentation_exact _ _).eq]
  exact Request.ordinary (d := d) (z := A.base) (b := b) (eval_lift _ _)

end JCA.Repeated
