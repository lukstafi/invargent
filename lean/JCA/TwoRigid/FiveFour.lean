import JCA.TwoRigid.Five

namespace JCA.TwoRigid.Four
open Chains Spec
variable {C S : Type}

inductive Name
  | check
  | emit
  | tail (b : Bool)
  deriving DecidableEq

def names : Binary.Cover Name where
  items := [.check,.emit,.tail false,.tail true]
  complete := by rintro (_|_|(_|_)) <;> simp

variable (P : Spec C S) (x : Data C)

/-- Both emitters share a single variable. Its left reading duplicates
    the source tree. The right reading contains both required shapes.
    The input x occurs once, in the first shape. -/
def rhs : Bool → Name → Expression C S Name
  | false, .check => Five.var .check
  | false, .emit => .fork (Five.var .check) (Five.var .check)
  | false, .tail b => .leaf (.inl (.ok b false))
  | true, .check => .leaf (.inl (.check false P.accept))
  | true, .tail b => Five.var (.tail b)
  | true, .emit =>
    .fork (Five.frame x false (Five.var (.tail false)))
      (Five.frame x true (Five.var (.tail true)))

def system : Chains.System Bool (Symbol C S) Name := Five.compile P names (rhs P x)

theorem left_inv {l r a b : Raw C S} (h : left l r = .fork a b) : l = a ∧ r = b := by
  unfold left at h
  split at h
  · split at h
    · contradiction
    · exact Data.fork.inj h
  · exact Data.fork.inj h

theorem right_inv {l r a b : Raw C S} (h : P.right l r = .fork a b) : l = a ∧ r = b := by
  unfold Spec.right at h
  split at h
  · split at h
    · contradiction
    · exact Data.fork.inj h
  · exact Data.fork.inj h

theorem split_pair {c t : Raw C S} {v : Bool → Raw C S}
    (check : P.read true c = .leaf (.check false P.accept))
    (tail : ∀ b, P.read false (v b) = .leaf (.ok b false))
    (l : P.read false t = P.read false (.fork c c))
    (r : P.read true t = P.read true
      (.fork (Five.target x false (v false)) (Five.target x true (v true)))) :
    ∃ e, Five.Valid P x c e v := by
  have a := test_read c check
  have p := plain_read (v false) (tail false)
  have q := (Five.target_plain x p).free P
  change P.read false t = left (P.read false c) (P.read false c) at l
  rw [a.free] at l
  change P.read true t = P.right (P.read true (Five.target x false (v false)))
    (P.read true (Five.target x true (v true))) at r
  have eq : ∀ u, P.right (P.read true (Five.target x false (v false))) u =
      .fork (P.read true (Five.target x false (v false))) u := by
    rw [Five.normalize_target P x p]
    exact q
  rw [eq] at r
  cases t with
  | leaf s => cases s <;> cases l
  | fork t u =>
    obtain ⟨l₀,l₁⟩ := left_inv (l := P.read false t) (r := P.read false u) l
    obtain ⟨r₀,r₁⟩ := right_inv P (l := P.read true t) (r := P.read true u) r
    refine ⟨fun b => if b then u else t,check,tail,?_,?_⟩
    · rintro (_|_)
      · exact l₀
      · exact l₁
    · rintro (_|_)
      · exact r₀
      · exact r₁

theorem reduction : (∃ d, (system P x).Solves d) ↔ P.Fits x := by
  unfold system
  simp only [Five.compiled]
  constructor
  · rintro ⟨d,h⟩
    have r := h true .emit
    rw [rhs,value,Five.value_frame,Five.value_frame] at r
    obtain ⟨e,v⟩ := split_pair P x (c := d .check) (t := d .emit)
      (v := fun b => d (.tail b)) (h true .check) (fun b => h false (.tail b)) (h false .emit) r
    exact Five.extract P x v
  · intro h
    obtain ⟨c,e,v,a⟩ := Five.build P x h
    let d : Name → Raw C S
      | .check => c
      | .emit => .fork (e false) (e true)
      | .tail b => v b
    refine ⟨d,?_⟩
    intro side n
    cases n with
    | check => cases side; rfl; exact a.check
    | tail b => cases side; exact a.tail b; rfl
    | emit =>
      cases side
      · change P.read false (.fork (e false) (e true)) = P.read false (.fork c c)
        rw [Spec.read,Spec.read,a.source,a.source]
      · rw [rhs,value,Five.value_frame,Five.value_frame]
        change P.read true (.fork (e false) (e true)) = _
        rw [Spec.read,Spec.read,a.image,a.image]
        rfl

end JCA.TwoRigid.Four
