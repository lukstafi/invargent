import JCA.Groups.Rows
import JCA.Presentation

namespace JCA.Groups
open Words Pattern Wire
variable {S : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (b : Letter rank) (w : Fin n → List (Letter rank))

def model : Wire n → Pattern rank (Wire n)
  | z i => lift (applyWord (w i) s.base)
  | h i j => hole (h i j)
  | y i j => spell (w i) (hole (h i j))

def atInputs (x : Ports n (Tree rank)) : Wire n → Tree rank
  | z i => applyWord (w i) s.base
  | h i j => x i j
  | y i j => applyWord (w i) (x i j)

theorem played (x : Ports n (Tree rank)) : inst (model s w) (atInputs s w x) := by
  refine ⟨atInputs s w x,fun c => ?_⟩
  cases c <;> simp [model,atInputs,Pattern.eval]

theorem every {v} (ok : inst (model s w) v) : ∃ x, v = atInputs s w x := by
  obtain ⟨θ,hv⟩ := ok
  refine ⟨fun i j => θ (h i j),?_⟩
  funext c
  cases c <;> simp [atInputs,hv,model,Pattern.eval]

def set (x : Fin n → Tree rank) : Ports n (Tree rank) := fun i j =>
  if j.val = 0 then x i else applyWord (label s b i j.val) s.base

@[simp] theorem set_zero (x : Fin n → Tree rank) (i) : set s b x i 0 = x i := rfl

theorem tagged (x : Fin n → Tree rank) : Holds (tags s b n) (atInputs s w (set s b x)) := by
  rw [tags_iff]
  simp [atInputs,set]

variable {low sample : Clause rank n}

theorem encode (x : Fin n → Tree rank)
    (fits : Holds low (atInputs s w (fun _ _ => s.base)))
    (sat : Holds sample (atInputs s w (set s b x))) :
    HasAnswer (pre s b sample) (post s low) := by
  refine ⟨_,graph (wires n) (model s w),?_⟩
  rw [(graph_presents listed _).eq]
  rintro (_|(_|_))
  · refine ⟨⟨_,played s w (fun _ _ => s.base),(meet_iff _).mpr (fun _ _ => rfl)⟩,?_⟩
    intro v val prem
    obtain ⟨z,rfl⟩ := every s w val
    have fixed : z = fun _ _ => s.base := by
      funext i j
      exact left_cancel (w i) ((meet_iff _).mp prem i j)
    subst z
    exact (both ..).mpr ⟨(pins_iff ..).mpr (fun _ _ => rfl),fits⟩
  · refine ⟨⟨_,played s w (fun i _ => signal s i),(grouped_iff ..).mpr (fun _ _ => rfl)⟩,?_⟩
    intro v val prem
    obtain ⟨z,rfl⟩ := every s w val
    have fixed : z = fun i _ => signal s i :=
      funext fun i => funext fun j => (grouped_iff ..).mp prem i j
    subst z
    exact (agree_iff ..).mpr (fun _ _ => rfl)
  · exact ⟨⟨_,played s w (set s b x),(both ..).mpr ⟨tagged s b w x,sat⟩⟩,by simp [post,Holds]⟩

end JCA.Groups
