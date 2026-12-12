import JCA.Programs.Shift

namespace JCA.Programs.Fixed.Pair
open Binary.Signature Branching Pattern

variable {V H : Type} (p : Pair V) (xs : Roster V) (t : T)

def extra (Q : V → Term H) : Option V → Term (Option H)
  | none => hole none
  | some x => (Q x).sub up

def liftG (g : V → T) (w : T) : Option V → T
  | none => w
  | some x => g x

theorem lifted {Q : V → Term H} {g : V → T} (h : inst Q g) (w : T) :
    inst (extra Q) (liftG g w) := by
  obtain ⟨θ,e⟩ := h
  refine ⟨liftG θ w,?_⟩
  rintro (_|x)
  · rfl
  · rw [extra,eval_sub]; exact e x

theorem dropped {Q : Option V → Term H} {g : Option V → T} (h : inst Q g) :
    inst (fun x => Q (some x)) (forget g) := by
  obtain ⟨θ,e⟩ := h
  exact ⟨θ,fun _ => e _⟩

theorem forget_extra {Q : V → Term H} {g : Option V → T} (h : inst (extra Q) g) :
    inst Q (forget g) := by
  obtain ⟨θ,e⟩ := h
  refine ⟨forget θ,?_⟩
  intro x
  rw [forget,e,extra,eval_sub]
  rfl

def Shifted (Q : Option V → Term H) :=
  Answers (fun i => [(p.shift xs).post t i]) (fun i => [(p.shift xs).pre i]) (inst Q)

theorem fill_big (g : V → T) (x : V) :
    (g x).nodes < (p.fill xs t false g).nodes := by
  have occ : occurs x (list fun j : xs.Id => (hole (xs.items.get j) : Term V)) := by
    apply occurs_list _ (xs.key x)
    rw [xs.at_key]; rfl
  apply Nat.lt_of_le_of_lt (occurs_size occ g)
  simp only [fill,Bool.false_eq_true,if_false,pair]
  exact Tree.smaller (rank := arity) (g := true)
    (fun i => if i.val = 0 then (p.rhs.write t).eval g
      else (list fun j : xs.Id => hole (xs.items.get j)).eval g) ⟨1,by decide⟩

/-- Every answer to the new pair exposes the fresh slot as one bare
    parameter. Its first-row value strictly contains all old values. -/
theorem excluded {Q : Option V → Term H} (h : p.Shifted xs t Q) :
    ∃ y, Q none = hole y ∧ ∀ x, ¬ occurs y (Q (some x)) := by
  obtain ⟨g,⟨θ,e⟩,pre⟩ := (h false).1
  obtain ⟨u,⟨ρ,f⟩,other⟩ := (h true).1
  have first := (e none).symm.trans ((p.test_iff xs t false g).mp pre).2
  have second := (f none).symm.trans ((p.test_iff xs t true u).mp other).2
  cases eq : Q none with
  | node s args =>
    rw [eq] at first second
    cases (Tree.node.inj first).1.symm.trans (Tree.node.inj second).1
  | hole y =>
    refine ⟨y,rfl,?_⟩
    intro x occ
    have small : (θ y).nodes ≤ (g (some x)).nodes := by
      rw [e]; exact occurs_size occ θ
    rw [eq,eval] at first
    rw [first] at small
    exact Nat.not_le_of_lt (p.fill_big xs t (forget g) x) small

theorem free {Q : Option V → Term H} (h : p.Shifted xs t Q)
    {g : V → T} (ok : inst (fun x => Q (some x)) g) (u : T) :
    inst Q (liftG g u) := by
  classical
  obtain ⟨θ,e⟩ := ok
  obtain ⟨y,eq,avoid⟩ := p.excluded xs t h
  refine ⟨fun z => if z = y then u else θ z,?_⟩
  rintro (_|x)
  · simp [liftG,eq,eval]
  · refine (e x).trans (congr_eval _ ?_)
    intro z occ
    split
    · rename_i same; subst z; exact (avoid _ occ).elim
    · rfl

end JCA.Programs.Fixed.Pair
