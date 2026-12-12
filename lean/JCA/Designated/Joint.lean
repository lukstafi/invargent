import JCA.Designated.Substitution
import JCA.Certificate.Common

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) (mode : Rule)
    (D C : System rank n) (pub : Comparison n)

/-- A presentation and witness tuple with an active point in the image
    of the substitution. The values before substitution need not form
    a winning play. Relevance still ranges over all ordinary rows. -/
structure Joint (E : System rank n) (σ : Bodies rank n) : Prop where
  escape : Escape U K order mode (embed E)
  allowed : Allowed T pub σ
  validity : (originalGame U).Wins (E.map (Eqn.map σ))
  active : ∃ γ, Holds ((E ++ D).map (Eqn.map σ)) γ
  relevance : ∀ t, Holds E t → Holds D t → Holds C t

def HasJoint := ∃ E σ, Joint U K order T mode D C pub E σ

variable {U K order T mode D C pub} {E : System rank n} {σ : Bodies rank n}

theorem joint_active (h : Joint U K order T mode D C pub E σ) :
    ∃ γ, let η := fun i => (σ i).eval γ
         Holds E η ∧ Holds D η := by
  obtain ⟨γ,s⟩ := h.active
  rw [holds_map] at s
  exact ⟨γ,fun e m => s e (List.mem_append_left _ m),
    fun e m => s e (List.mem_append_right _ m)⟩

theorem joint_core (h : Joint U K order T mode D C pub E σ) :
    ∃ F, F.length ≤ n ∧ Joint U K order T mode D C pub F σ := by
  obtain ⟨γ,e,d⟩ := joint_active h
  obtain ⟨_,r,len⟩ := guided_fin e
  obtain ⟨F,sub,b,enough⟩ := core_run r
  obtain ⟨p,l,v⟩ := h.validity
  refine ⟨F,Nat.le_trans b len,escape_sublist (sub.map _) h.escape,h.allowed,
    ⟨p,l,fun t i m => v t i ((sub.map _).subset m)⟩,⟨γ,(holds_map ..).mpr ?_⟩,
    fun t f => h.relevance t (enough t f)⟩
  exact fun i m => (List.mem_append.mp m).elim (fun mem => e i (sub.subset mem)) (d i)

theorem joint_small (W : Written D C) (A : Alphabet rank)
    (small : E.length ≤ n) (h : Joint U K order T mode D C pub E σ) :
    ∃ F τ, Bounded (limit n W.nodes.length) F ∧
      (∀ i, Decision.Within (limit n W.nodes.length) (τ i)) ∧
      Joint U K order T mode D C pub F τ := by
  obtain ⟨γ,e,d⟩ := joint_active h
  let η := fun i => (σ i).eval γ
  obtain ⟨P,extra,b,l,size,esc,hit,pre,_,post⟩ :=
    compress W A γ small h.escape e d h.relevance
  let Q := swap P extra
  let τ := fun i => Q.project (σ i)
  have eq : (fun i => (σ i).eval γ) = η := rfl
  have sub : Holds (E.map (Eqn.map σ)) γ := (holds_map ..).mpr e
  have wins := project_wins Q A sub h.validity
  rw [show Q = swap P extra from rfl,swap_map P extra σ eq] at wins
  refine ⟨_,τ,size,?_,esc,⟨?_,?_⟩,wins,⟨Q.witness,?_⟩,post⟩
  · intro i
    have marked : (σ i).eval γ ∈ Q.marks := P.inputs i
    exact Decision.within_eval (Nat.le_trans (Q.depth _ b _ marked) (Nat.mul_le_mul_right _ l))
  · intro i hi
    simp only [τ,h.allowed.1 i hi,Q.hole]
  · exact fun i hi j occ => h.allowed.2 i hi j (Q.scope _ _ occ)
  · rw [holds_map,show (fun i => (τ i).eval Q.witness) = P.witness from swap_eval P extra σ eq]
    exact fun i m => (List.mem_append.mp m).elim (hit i) (pre i)

variable [DecidablePred T] (priv : Mask n)

theorem joint_single (h : Joint U K order T mode D C pub E σ) :
    Single U K order T mode D C pub priv E := by
  obtain ⟨γ,e,d⟩ := joint_active h
  exact single_iff.mpr ⟨h.escape,(by_substitution U T pub priv E).mpr
    ⟨_,h.allowed,h.validity⟩,⟨_,e,d⟩,h.relevance⟩

/-- An input-only premise can be made true in a winning play by setting
    the retained inputs as in any ordinary active row. -/
theorem joint_of_inputs (inputs : InputOnly (retained U T) D)
    (one : Single U K order T mode D C pub priv E) :
    ∃ σ, Joint U K order T mode D C pub E σ := by
  obtain ⟨esc,v,⟨t,_,d⟩,r⟩ := single_iff.mp one
  obtain ⟨σ,a,w⟩ := (by_substitution U T pub priv E).mp v
  obtain ⟨play,l,win⟩ := w
  refine ⟨σ,esc,a,⟨play,l,win⟩,⟨play t,(holds_map ..).mpr ?_⟩,r⟩
  have pre : Holds D (fun i => (σ i).eval (play t)) := by
    apply input_substitution inputs _ d
    intro i hi
    rw [a.1 i hi.2,eval]
    exact (l.1 i hi.1 t).symm
  exact fun e m => (List.mem_append.mp m).elim ((holds_map ..).mp (win t) e) (pre e)

theorem inputs_joint (inputs : InputOnly (retained U T) D) :
    HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv ↔
      HasJoint U K order T mode D C pub := by
  constructor
  · intro yes
    obtain ⟨E,_,h⟩ := core.mp yes
    exact ⟨E,joint_of_inputs priv inputs h⟩
  · exact fun ⟨_,_,h⟩ => ⟨Empty,_,joint_single priv h⟩

end JCA.Designated
