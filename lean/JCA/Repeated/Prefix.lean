import JCA.Repeated.Freeze

namespace JCA.Repeated
open Pattern LinearExamples

variable {h p : Nat} {S : Type} {r : S → Nat}
    (d : Fin h → Tree r) (z : Tree r) (b : Pattern r (Fin p))

def tuple (x : Names h p) : Pattern r (Fin p) :=
  match unpack x with
  | .data i => lift (d i)
  | .saved => lift z
  | .input j => hole j
  | .output => b

theorem scope : Fresh (U h p) (tuple d z b) := by
  intro x hx
  obtain ⟨i,rfl⟩ := universal hx
  refine ⟨i,by simp [tuple],?_⟩
  intro y
  apply by_coord y
  intro c lt
  cases c with
  | data | saved => simp [tuple]
  | input j =>
    have : j < i := by simp only [pos,Fin.lt_def] at lt; omega
    simp [tuple,occurs,show i ≠ j by omega]
  | output => simp only [pos,Fin.lt_def] at lt; omega

def atInputs (σ : Fin p → Tree r) (v : Names h p) := (tuple d z b v).eval σ

theorem instance_at (σ : Fin p → Tree r) : inst (tuple d z b) (atInputs d z b σ) :=
  ⟨σ,fun _ => rfl⟩

namespace Request
variable {d z b} {Q : Request r h p}

theorem applies_iff (d : Fin h → Tree r) (z : Tree r) (b : Pattern r (Fin p))
    (Q : Request r h p) (σ : Fin p → Tree r) :
    Holds Q.premise (atInputs d z b σ) ↔ σ = Q.ask d := by
  rw [Q.pre]
  simp only [atInputs,tuple,dataAt,inputAt,unpack_pos,eval_lift,eval]
  exact funext_iff.symm

theorem result_iff (d : Fin h → Tree r) (z : Tree r) (b : Pattern r (Fin p))
    (Q : Request r h p) (σ : Fin p → Tree r) :
    Holds Q.conclusion (atInputs d z b σ) ↔ b.eval σ = Q.result d z := by
  rw [Q.post]
  simp only [atInputs,tuple,dataAt,outputAt,savedAt,unpack_pos,eval_lift]

theorem ordinary (ok : b.eval (Q.ask d) = Q.result d z) :
    Ordinary Q.premise Q.conclusion (inst (tuple d z b)) := by
  intro _
  constructor
  · exact ⟨_,instance_at d z b _,(Q.applies_iff d z b _).mpr rfl⟩
  · rintro g ⟨σ,eq⟩ pre
    have same : g = atInputs d z b σ := funext eq
    rw [same] at pre ⊢
    exact (Q.result_iff d z b σ).mpr (by rw [(Q.applies_iff d z b _).mp pre]; exact ok)

theorem covered (ok : b.eval Q.right = z) :
    LinearExamples.Covers [sample h Q.right] (inst (tuple d z b)) := by
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨_,instance_at d z b Q.right,(sample_iff _ _).mpr ?_⟩
  simp only [atInputs,tuple,outputAt,inputAt,savedAt,unpack_pos,eval_lift,eval]
  exact ⟨fun _ => trivial,ok⟩

/-- Round 35, the ordinary implication plus one repeated blank. -/
theorem prefix_iff (A : Alphabet r) (Q : Request r h p) :
    Prefix (U h p) Q.premise Q.conclusion [sample h Q.right] ↔ Q.Solvable := by
  rw [LinearExamples.prefix_iff A]
  constructor
  · rintro ⟨X,P,fresh,ord,examples⟩
    exact Q.extract fresh ord (examples _ (.head _))
  · rintro ⟨d,z,b,ok⟩
    exact ⟨Fin p,_,scope d z b,ordinary ok.1,covered ok.2⟩

end Request
end JCA.Repeated
