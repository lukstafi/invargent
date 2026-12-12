import JCA.Repeated.Counts

namespace JCA.Repeated
open Pattern LinearExamples

variable {h p : Nat} {S X : Type} {r : S → Nat}
  {P : Names h p → Pattern r X}

/-- Freeze the nuisance parameters at the example witness. Keep the
    parameters of the input block as formal arguments of the body. -/
noncomputable def frozen (P : Names h p → Pattern r X) (ρ : X → Tree r) (x : X) :
    Pattern r (Fin p) := by
  classical
  exact if a : ∃ i, P (inputAt h i) = hole x then hole a.choose else lift (ρ x)

noncomputable def play (P : Names h p → Pattern r X) (ρ : X → Tree r)
    (σ : Fin p → Tree r) (v : Names h p) := ((P v).sub (frozen P ρ)).eval σ

theorem plays (ρ : X → Tree r) (σ : Fin p → Tree r) : inst P (play P ρ σ) :=
  ⟨fun x => (frozen P ρ x).eval σ, fun v => eval_sub (P v) (frozen P ρ) σ⟩

theorem fresh_slot (fresh : Fresh (U h p) P) (i : Fin p) {x : X}
    (bare : P (inputAt h i) = hole x) (v : Names h p) (early : v < inputAt h i) :
    ¬ occurs x (P v) := by
  obtain ⟨y,eq,no⟩ := fresh _ (u_input i)
  have same := Pattern.hole.inj (eq.symm.trans bare)
  exact same ▸ no _ early

theorem distinct (fresh : Fresh (U h p) P) {i j : Fin p} {x : X}
    (a : P (inputAt h i) = hole x) (b : P (inputAt h j) = hole x) : i = j := by
  rcases (show i < j ∨ i = j ∨ j < i by omega) with lt | eq | gt
  · have earlier : inputAt h i < inputAt h j := by simp only [inputAt,pos,Fin.lt_def]; omega
    exact (fresh_slot fresh j b _ earlier (by rw [a]; exact rfl)).elim
  · exact eq
  · have earlier : inputAt h j < inputAt h i := by simp only [inputAt,pos,Fin.lt_def]; omega
    exact (fresh_slot fresh i a _ earlier (by rw [b]; exact rfl)).elim

theorem inputs (fresh : Fresh (U h p) P) (ρ : X → Tree r) (σ : Fin p → Tree r) (i : Fin p) :
    play P ρ σ (inputAt h i) = σ i := by
  obtain ⟨x,e,_⟩ := fresh _ (u_input i)
  have a : ∃ j, P (inputAt h j) = hole x := ⟨i,e⟩
  unfold play inputAt
  rw [e,sub,frozen,dif_pos a,eval,distinct fresh a.choose_spec e]

theorem early (fresh : Fresh (U h p) P) (ρ : X → Tree r) (σ : Fin p → Tree r)
    (v : Names h p) (before : v.val ≤ h) : play P ρ σ v = (P v).eval ρ := by
  rw [play,eval_sub]
  apply congr_eval
  intro x occ
  unfold frozen
  split
  · rename_i a
    have earlier : v < inputAt h a.choose := by simp only [inputAt,pos,Fin.lt_def]; omega
    exact (fresh_slot fresh _ a.choose_spec v earlier occ).elim
  · exact eval_lift _ _

theorem retain (ρ : X → Tree r) {σ : Fin p → Tree r}
    (hit : ∀ i, (P (inputAt h i)).eval ρ = σ i) (v : Names h p) :
    play P ρ σ v = (P v).eval ρ := by
  rw [play,eval_sub]
  apply congr_eval
  intro x _
  unfold frozen
  split
  · rename_i a
    rw [eval,← hit,a.choose_spec,eval]
  · exact eval_lift _ _

namespace Request
variable (Q : Request r h p)

/-- Any completion of the repeated-blank sample supplies common values
    of the data and saved result, even if the active witness used others. -/
theorem extract (fresh : Fresh (U h p) P)
    (ordinary : Ordinary Q.premise Q.conclusion (inst P))
    (hit : ∃ g, inst P g ∧ inst (sample h Q.right) g) : Q.Solvable := by
  obtain ⟨g,⟨ρ,eq⟩,covered⟩ := hit
  rw [sample_iff,funext eq] at covered
  let d := fun i => (P (dataAt p i)).eval ρ
  let z := (P (savedAt h p)).eval ρ
  let body := (P (outputAt h p)).sub (frozen P ρ)
  let σ := Q.ask d
  let active := play P ρ σ
  have data : (fun i => active (dataAt p i)) = d :=
    funext fun i => early fresh ρ σ _ (by simp only [dataAt,pos]; omega)
  have result : active (savedAt h p) = z := early fresh ρ σ _ (Nat.le_refl _)
  have applies : Holds Q.premise active := by
    rw [pre,data]
    exact inputs fresh ρ σ
  have h := (Q.post _).mp ((ordinary ()).2 active (plays ρ σ) applies)
  rw [data,result] at h
  exact ⟨d,z,body,h,(retain ρ covered.1 (outputAt _ _)).trans covered.2⟩

end Request
end JCA.Repeated
