import JCA.Words.Recover

namespace JCA.Words.Row
open Pattern
variable {S X H : Type} {rank : S → Nat}
    (s : Signature rank) (σ : X → List (Letter rank)) {m : Bool → H}

/-- Any two trees can be plugged into distinct marker parameters. -/
theorem realize (diff : m false ≠ m true) (t u : Tree rank) :
    ∃ θ : H → Tree rank, θ (m false) = t ∧ θ (m true) = u := by
  classical
  exact ⟨fun x => if x = m false then t else u,by simp,by simp [Ne.symm diff]⟩

theorem split_ok (diff : m false ≠ m true) (b : Bool) :
    Works s (s.model σ m) (.split b) := by
  simp [Works,premise,result,Holds,values,Signature.model,Pattern.eval]
  cases b with
  | false => exact realize diff _ _
  | true =>
    obtain ⟨θ,h,t⟩ := realize diff s.tip s.base
    exact ⟨θ,t,h⟩

theorem grow_ok (m : Bool → H) (x : X) (b : Bool) :
    Works s (s.model σ m) (.grow x b) := by
  simp [Works,premise,result,Holds,values,Signature.model,Pattern.eval]
  exact ⟨fun _ => next s.g (applyWord (σ x) s.base),rfl⟩

theorem pin_ok (m : Bool → H) (x : X) (b : Bool) :
    Works s (s.model σ m) (.pin x b) := by
  simp [Works,premise,result,Holds,values,Signature.model,Pattern.eval]
  exact ⟨⟨fun _ => s.base,rfl⟩,fun _ eq => left_cancel _ eq⟩

theorem sync_ok (m : Bool → H) (x : X) :
    Works s (s.model σ m) (.sync x) := by
  simp [Works,premise,result,Holds,values,Signature.model,Pattern.eval]
  exact ⟨⟨fun _ => s.base,rfl⟩,fun _ eq => congrArg (applyWord (σ x)) eq⟩

theorem controls_ok (m : Bool → H) (x : X) : ∀ r ∈ controls x, Works s (s.model σ m) r := by
  simp [controls,grow_ok,pin_ok,sync_ok]

theorem product_iff (diff : m false ≠ m true) (x y z : X) :
    Works s (s.model σ m) (.test (.product x y z)) ↔ σ x ++ σ y = σ z := by
  simp [Works,premise,result,Holds,values,Signature.model,Pattern.eval]
  obtain ⟨θ,lo,hi⟩ := realize diff (applyWord (σ y) s.base) s.base
  have sat : θ (m false) = applyWord (σ y) (θ (m true)) := by rw [lo,hi]
  constructor
  · rintro ⟨_,h⟩
    apply right_cancel (θ (m true))
    rw [apply_append,← sat]
    exact h θ sat
  · intro eq
    refine ⟨⟨θ,sat⟩,fun φ guard => ?_⟩
    rw [guard,← apply_append,eq]

theorem test_iff (diff : m false ≠ m true) (g : Gate (Letter rank) X) :
    Works s (s.model σ m) (.test g) ↔ g.Holds σ := by
  have sat : ∃ _ : H → Tree rank, True := ⟨fun _ => s.base,trivial⟩
  cases g with
  | product x y z => exact product_iff s σ diff x y z
  | unit x =>
    simp [Works,premise,result,Holds,values,Signature.model,Pattern.eval,Gate.Holds,sat]
    exact ⟨fun h => right_cancel s.base (v := []) (h (fun _ => s.base)),fun h θ => by rw [h]; rfl⟩
  | letter a x y =>
    simp [Works,premise,result,Holds,values,Signature.model,Pattern.eval,Gate.Holds,sat]
    exact ⟨fun h => right_cancel s.base (u := a :: σ x) (h (fun _ => s.base)),
      fun h θ => by rw [← h]; rfl⟩
  | copy x y =>
    simp [Works,premise,result,Holds,values,Signature.model,Pattern.eval,Gate.Holds,sat]
    exact ⟨fun h => right_cancel s.base (h (fun _ => s.base)),fun h θ => by rw [h]⟩

end JCA.Words.Row
