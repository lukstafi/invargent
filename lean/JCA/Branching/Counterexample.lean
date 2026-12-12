import JCA.Branching.Leaves

/- The converse for a padded ternary constructor does not extend to
   arbitrary binary instances, even when there are just two rows. -/
namespace JCA.Branching.Counterexample
open Pattern Binary.Signature

inductive Name where
  | x | i | j | k
open Name

def names : List Name := [x,i,j,k]

theorem complete : ∀ v, v ∈ names := by
  intro v; cases v <;> simp [names]

def b : T := pair atom atom
def c : T := pair atom b
def d : T := pair b atom

theorem a_ne_b : atom ≠ b := fun h => Bool.noConfusion (Tree.node.inj h).1

theorem pair_inj {s t u v : T} (h : pair s t = pair u v) : s = u ∧ t = v := by
  have eq := eq_of_heq (Tree.node.inj h).2
  exact ⟨congrFun eq ⟨0,by decide⟩,congrFun eq ⟨1,by decide⟩⟩

theorem b_ne_c : b ≠ c := fun h => a_ne_b (pair_inj h).2
theorem b_ne_d : b ≠ d := fun h => a_ne_b (pair_inj h).1
theorem c_ne_d : c ≠ d := fun h => a_ne_b (pair_inj h).1

def D : Bool → Constraint arity Name
  | false => [⟨hole x, lift b⟩]
  | true => [⟨hole i, lift b⟩, ⟨hole j, lift c⟩, ⟨hole k, lift d⟩]

def C : Bool → Constraint arity Name
  | false => [⟨hole i, lift atom⟩, ⟨hole j, lift atom⟩, ⟨hole k, lift atom⟩]
  | true => []

theorem pre (g : Name → T) : Holds (D false) g ↔ g x = b := by
  simp [D,Holds,eval]

theorem post (g : Name → T) :
    Holds (C false) g ↔ g i = atom ∧ g j = atom ∧ g k = atom := by
  simp [C,Holds,eval]

theorem pins (g : Name → T) : Holds (D true) g ↔ g i = b ∧ g j = c ∧ g k = d := by
  simp [D,Holds,eval]

variable {H : Type}

theorem bare {ω ρ : H → T} {p : Term H} {s t : T}
    (one : p.eval ω = atom) (two : p.eval ρ = pair s t) : ∃ h, p = hole h := by
  cases p with
  | hole h => exact ⟨h,rfl⟩
  | node g args =>
    exact Bool.noConfusion ((Tree.node.inj one).1.symm.trans (Tree.node.inj two).1)

theorem needed {ω : H → T} {p : Term H} {h : H}
    (one : p.eval ω = b) (force : ∀ θ, p.eval θ = b → θ h = atom) :
    occurs h p := by
  classical
  apply Classical.byContradiction
  intro no
  let ρ := fun y => if y = h then b else ω y
  have eq : p.eval ρ = p.eval ω := by
    apply congr_eval
    intro y occ
    exact if_neg fun (same : y = h) => no (same ▸ occ)
  exact a_ne_b (by simpa [ρ] using (force ρ (eq.trans one)).symm)

theorem one_leaf {p : Term H} {h : H} {ω : H → T} (one : p.eval ω = atom)
    (occ : occurs h p) : p = hole h := by
  cases p with
  | hole y => exact congrArg _ (Eq.symm occ)
  | node g args =>
    have eq := (Tree.node.inj one).1
    subst g
    obtain ⟨z,_⟩ := occ
    exact nomatch z

/-- A term matching f(a,a) cannot simultaneously constrain three
    distinct parameters. -/
theorem at_most_two {u v w : H} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    {p : Term H} {ω : H → T} (one : p.eval ω = b) (hu : occurs u p)
    (hv : occurs v p) (hw : occurs w p) : False := by
  cases p with
  | hole h => exact uv (Eq.trans hu (Eq.symm hv))
  | node g args =>
    have eq := (Tree.node.inj one).1
    subst g
    have either (h : H) (occ : occurs h (node true args)) :
        args ⟨0,by decide⟩ = hole h ∨ args ⟨1,by decide⟩ = hole h := by
      obtain ⟨z,hz⟩ := occ
      have leaf : (args z).eval ω = atom := by
        have val := congrFun (eq_of_heq (Tree.node.inj one).2) z
        rcases two z with rfl | rfl <;> exact val
      have at_z := one_leaf leaf hz
      rcases two z with rfl | rfl
      · exact .inl at_z
      · exact .inr at_z
    rcases either _ hu with a | a <;> rcases either _ hv with b | b <;>
      rcases either _ hw with c | c <;>
      first
      | exact uv (Pattern.hole.inj (a.symm.trans b))
      | exact uw (Pattern.hole.inj (a.symm.trans c))
      | exact vw (Pattern.hole.inj (b.symm.trans c))

theorem impossible : ¬ HasAnswer D C := by
  intro h
  obtain ⟨H,p,ok⟩ := (answers_are_patterns false complete D C).mp h
  obtain ⟨⟨g,⟨ω,ew⟩,test⟩,rel⟩ := ok false
  obtain ⟨t,⟨ρ,er⟩,pin⟩ := (ok true).1
  have after := (post g).mp (rel g ⟨ω,ew⟩ test)
  have hx := (pre g).mp test
  rw [funext ew] at after hx
  rw [pins,funext er] at pin
  obtain ⟨u,eu⟩ := bare after.1 pin.1
  obtain ⟨v,ev⟩ := bare after.2.1 pin.2.1
  obtain ⟨w,ew⟩ := bare after.2.2 pin.2.2
  simp only [eu,ev,ew,eval] at pin
  have uv : u ≠ v := fun e => b_ne_c (pin.1.symm.trans ((congrArg ρ e).trans pin.2.1))
  have uw : u ≠ w := fun e => b_ne_d (pin.1.symm.trans ((congrArg ρ e).trans pin.2.2))
  have vw : v ≠ w := fun e => c_ne_d (pin.2.1.symm.trans ((congrArg ρ e).trans pin.2.2))
  have forced (θ : H → T) (hit : (p x).eval θ = b) :
      θ u = atom ∧ θ v = atom ∧ θ w = atom := by
    let q := fun z => (p z).eval θ
    have yes := (post q).mp (rel q ⟨θ,fun _ => rfl⟩ ((pre q).mpr hit))
    simpa only [q,eu,ev,ew,eval] using yes
  exact at_most_two uv uw vw hx (needed hx fun θ h => (forced θ h).1)
    (needed hx fun θ h => (forced θ h).2.1) (needed hx fun θ h => (forced θ h).2.2)

end JCA.Branching.Counterexample

namespace JCA.Branching.Counterexample
open Pattern Binary.Signature Name

variable {S : Type} {r : S → Nat} (P : Padding r)

variable (F : Frames arity r)

theorem padded_ground {V : Type} (g : V → Tree r) (t : T) :
    (F.term (lift t)).eval g = F.tree t := by
  induction t with
  | node s args ih => simp only [lift,Frames.term,eval_sub,Frames.tree,ih]

theorem pre_pad (g : Name → Tree r) :
    Holds (F.translate (D false)) g ↔ g x = F.tree b := by
  simp [Frames.translate,D,Holds,Frames.eqn,padded_ground,Frames.term,eval]

theorem post_pad (g : Name → Tree r) :
    Holds (F.translate (C false)) g ↔
      g i = F.tree atom ∧ g j = F.tree atom ∧ g k = F.tree atom := by
  simp [Frames.translate,C,Holds,Frames.eqn,padded_ground,Frames.term,eval]

theorem pins_pad (g : Name → Tree r) :
    Holds (F.translate (D true)) g ↔
      g i = F.tree b ∧ g j = F.tree c ∧ g k = F.tree d := by
  simp [Frames.translate,D,Holds,Frames.eqn,padded_ground,Frames.term,eval]

theorem branch_val :
    P.pad.tree b = Tree.node P.f (fun _ => P.pad.tree atom) := by
  unfold b pair
  rw [Frames.tree]
  change ((P.pair _ _).eval _) = _
  rw [Padding.pair,eval]
  congr 1; funext z
  split
  · rfl
  · split
    · rfl
    · change P.null.eval _ = (P.pad.frame false).eval _
      rw [Padding.null,eval]
      change Tree.node P.a _ = P.null.eval _
      rw [Padding.null,eval]
      congr 1; funext z; exact (P.zeroElim z).elim

def Captures (F : Frames arity r) :=
  ∀ {V : Type} (u v w : V), ∃ q : Pattern r V,
    ∀ θ, q.eval θ = F.tree b ↔ θ u = F.tree atom ∧ θ v = F.tree atom ∧ θ w = F.tree atom

theorem pad_captures (big : 3 ≤ r P.f) : Captures P.pad := by
  intro V u v w
  refine ⟨node P.f (fun z => if z.val = 0 then hole u else if z.val = 1 then hole v else hole w),?_⟩
  intro θ
  rw [eval,branch_val]
  constructor
  · intro hit
    have pin := eq_of_heq (Tree.node.inj hit).2
    exact ⟨congrFun pin P.first,congrFun pin P.second,congrFun pin ⟨2,big⟩⟩
  · rintro ⟨l,m,n⟩
    congr 1; funext z
    split
    · exact l
    · split <;> assumption

theorem captures (keep : F.Keeps) (unique : Sole (F.tree atom)) (none : NoBinary r) :
    Captures F := by
  intro V u v w
  have eq : F.tree b = eval (fun _ => F.tree atom) (F.frame true) := by
    simp [b,pair,Frames.tree]
  rw [eq]
  exact unique.three none (u := (⟨0,by decide⟩ : Fin (arity true))) (v := ⟨1,by decide⟩)
    (by decide) (keep true _) (keep true _) u v w

def witness (q : Pattern r Name) : Name → Pattern r Name
  | x => q
  | n => .hole n

theorem answer (cap : Captures F) :
    HasAnswer (fun row => F.translate (D row)) (fun row => F.translate (C row)) := by
  obtain ⟨q,h⟩ := cap i j k
  apply (answers_are_patterns true complete _ _).mpr
  refine ⟨Name,witness q,?_⟩
  intro row
  cases row
  · constructor
    · let ω : Name → Tree r := fun _ => F.tree atom
      exact ⟨_,⟨ω,fun _ => rfl⟩,(pre_pad F _).mpr ((h ω).mpr ⟨rfl,rfl,rfl⟩)⟩
    · rintro g ⟨θ,eq⟩ test
      rw [pre_pad,eq x] at test
      rw [post_pad,funext eq]
      exact (h θ).mp test
  · constructor
    · let θ : Name → Tree r
        | i => F.tree b
        | j => F.tree c
        | k => F.tree d
        | x => F.tree atom
      exact ⟨_,⟨θ,fun _ => rfl⟩,(pins_pad F _).mpr ⟨rfl,rfl,rfl⟩⟩
    · intro _ _ _ _ h
      cases h

theorem possible (big : 3 ≤ r P.f) : HasAnswer (P.rows D) (P.rows C) :=
  answer P.pad (pad_captures P big)

theorem padding_changes_existence (big : 3 ≤ r P.f) :
    ¬ HasAnswer D C ∧ HasAnswer (P.rows D) (P.rows C) := ⟨impossible,possible P big⟩

end JCA.Branching.Counterexample
