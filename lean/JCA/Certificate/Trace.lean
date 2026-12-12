import JCA.Certificate.Paths

namespace JCA.Certificate
open Pattern

variable {S : Type} {rank : S → Nat} {n : Nat}
    {η : Inputs rank n} {mark : Tree rank → Prop}

abbrev Choices (rank : S → Nat) := Tree rank → List (List Nat)

def Correct (mark : Tree rank → Prop) (plans : Choices rank) :=
  ∀ v ds, ds ∈ plans v → ∃ w, Segment mark v ds w

def Keeps (plans requested : Choices rank) := ∀ v ds, ds ∈ requested v → ds ∈ plans v

/-- Replaying a path only requires the projections between marks.
    It never inspects the interior of a compressed segment. -/
inductive Linked (η : Inputs rank n) (plans : Choices rank) (x : Fin n) (u : Term rank n) :
    Term rank n → Term rank n → Prop where
  | left : Linked η plans x u (.hole x) u
  | right : Linked η plans x u u (.hole x)
  | hop {g : S} {xs ys : Fin (rank g) → Term rank n} {ds : List Nat}
      (same : eval η (node g xs) = eval η (node g ys))
      (recorded : ds ∈ plans (eval η (node g xs)))
      (next : Linked η plans x u (pick ds (node g xs)) (pick ds (node g ys))) :
      Linked η plans x u (node g xs) (node g ys)

/-- At most one outgoing segment per start value for this descent. -/
structure Request (mark : Tree rank → Prop) where
  get : Choices rank
  correct : Correct mark get
  one : ∀ v, (get v).length ≤ 1

namespace Request

def empty (mark : Tree rank → Prop) : Request mark where
  get _ := []
  correct _ _ mem := by cases mem
  one _ := by decide

noncomputable def put (r : Request mark) {v ds w} (s : Segment mark v ds w) :
    Request mark := by
  classical
  exact {
    get := fun t => if t = v then [ds] else r.get t
    correct := by
      intro t path mem
      dsimp only at mem
      split at mem
      · rename_i eq
        subst t
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨_,s⟩
      · exact r.correct t path mem
    one := by
      intro t
      split
      · exact Nat.le_refl _
      · exact r.one _
  }

end Request

open Classical in
theorem record {p q u : Term rank n} {ds : List Nat} {x : Fin n}
    (w : Walk p q ds x u) (agree : p.eval η = q.eval η) (last : mark (η x)) :
    ∃ r : Request mark,
      (∀ v es, es ∈ r.get v → v.depth ≤ (p.eval η).depth) ∧
      ∃ es, ((es = [] ∧ mark (p.eval η)) ∨
        (¬ mark (p.eval η) ∧ ∃ t, Segment mark (p.eval η) es t)) ∧
      ∀ plans, Keeps plans r.get → Linked η plans x u (pick es p) (pick es q) := by
  induction w with
  | left =>
    exact ⟨Request.empty _,(fun _ _ h => by cases h),[],.inl ⟨rfl,last⟩,fun _ _ => .left⟩
  | right =>
    exact ⟨Request.empty _,(fun _ _ h => by cases h),[],.inl ⟨rfl,agree.symm ▸ last⟩,fun _ _ => .right⟩
  | @down g xs ys i ds x u next ih =>
    obtain ⟨r,below,es,ends,tail⟩ := ih (congrFun (eq_of_heq (Tree.node.inj agree).2) i) last
    let p := node g xs
    let q := node g ys
    have lt : ((xs i).eval η).depth < (p.eval η).depth :=
      Tree.shallower (g := g) (fun j => (xs j).eval η) i
    have seg : ∃ t, Segment mark (p.eval η) (i.val :: es) t := by
      rcases ends with ⟨rfl,yes⟩ | ⟨no,t,s⟩
      · exact ⟨_,.child (g := g) (fun j => (xs j).eval η) i yes⟩
      · exact ⟨_,.more (g := g) (fun j => (xs j).eval η) i no s⟩
    obtain ⟨t,s⟩ := seg
    have through (plans) (keep : Keeps plans r.get) :
        Linked η plans x u (pick (i.val :: es) p) (pick (i.val :: es) q) := by
      simp only [p,q,pick_node]; exact tail _ keep
    by_cases yes : mark (p.eval η)
    · refine ⟨r.put s,?_,[],.inl ⟨rfl,yes⟩,?_⟩
      · intro v ds mem
        simp only [Request.put] at mem
        split at mem
        · rename_i eq; subst v; exact Nat.le_refl _
        · exact Nat.le_trans (below _ _ mem) (Nat.le_of_lt lt)
      · intro plans keep
        apply Linked.hop (ds := i.val :: es) agree
        · apply keep
          simp [Request.put,p]
        · apply through
          intro v ds mem
          have ne : v ≠ p.eval η := fun eq =>
            Nat.not_lt_of_ge (below _ _ mem) (eq.symm ▸ lt)
          apply keep
          simp only [Request.put, if_neg ne]; exact mem
    · exact ⟨r,fun v d h => Nat.le_trans (below v d h) (Nat.le_of_lt lt),
        _,.inr ⟨yes,t,s⟩,through⟩

theorem request {p q u : Term rank n} {ds : List Nat} {x : Fin n}
    (w : Walk p q ds x u) (agree : p.eval η = q.eval η) (first : mark (p.eval η))
    (last : mark (η x)) :
    ∃ r : Request mark, ∀ plans, Keeps plans r.get → Linked η plans x u p q := by
  obtain ⟨r,_,es,ends,keep⟩ := record w agree last
  rcases ends with ⟨rfl,_⟩ | ⟨bad,_⟩
  · exact ⟨r,keep⟩
  · exact (bad first).elim

end JCA.Certificate

namespace JCA.Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    {η : Inputs rank n} {mark : Tree rank → Prop}
    {P : Constraint rank (Fin n)} {ps : List (Pivot rank (Fin n))}

def Marked (mark : Tree rank → Prop) (η : Inputs rank n) (P : Constraint rank (Fin n)) :=
  ∀ e ∈ P, mark (e.lhs.eval η)

inductive Recorded (η : Inputs rank n) (plans : Choices rank) :
    Constraint rank (Fin n) → List (Pivot rank (Fin n)) → Prop where
  | done {P} : Recorded η plans P []
  | step {P a ps} {e : Eqn rank (Fin n)} (mem : e ∈ P)
      (linked : Linked η plans a.var a.term e.lhs e.rhs)
      (fixed : (fun x => (a.bind x).eval η) = η)
      (rest : Recorded η plans (P.map (Eqn.map a.bind)) ps) : Recorded η plans P (a :: ps)

theorem collect (inputs : ∀ x, mark (η x)) (roots : Marked mark η P) (ok : Holds P η)
    (run : Run P ps) :
    ∃ r : Choices rank, Correct mark r ∧ (∀ v, (r v).length ≤ ps.length) ∧
      ∀ plans, Keeps plans r → Recorded η plans P ps := by
  induction run with
  | done => exact ⟨_,(Request.empty mark).correct,fun _ => Nat.zero_le _,fun _ _ => .done⟩
  | @step P a ps found rest ih =>
    have fixed := Pivot.preserves found ok
    have next := Pivot.next found ok
    have marked : Marked mark η (P.map (Eqn.map a.bind)) := by
      intro f mf
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mf
      simp only [Eqn.map, Pattern.eval_sub, fixed]
      exact roots e mem
    obtain ⟨r,correct,bound,tail⟩ := ih marked next
    obtain ⟨e,mem,w⟩ := found
    obtain ⟨s,link⟩ := request w (ok e mem) (roots e mem) (inputs a.var)
    refine ⟨fun v => s.get v ++ r v,?_,?_,?_⟩
    · intro v ds h
      exact Or.elim (List.mem_append.mp h) (s.correct v ds) (correct v ds)
    · intro v
      have := s.one v
      have := bound v
      simp only [List.length_append,List.length_cons]
      omega
    · intro plans keep
      exact .step mem (link plans (fun v d h => keep v d (List.mem_append_left _ h))) fixed
        (tail plans (fun v d h => keep v d (List.mem_append_right _ h)))

end JCA.Certificate
