import JCA.RationalWire.Final

/- Negative control. Remove just the tick on forward clock ports.
   A one-cell cycle then satisfies all edge tests and never has to
   deliver a finite payload. -/
namespace JCA.RationalTrees.Idle
open RationalReplay RationalWire

variable {X Q : Type} {l r : Q → T X} {x y : T X}

def loopPin (m : Monitor X) (b : Bool) (i : Idx) : Pins.Form X Unit :=
  ⟨.cons,four (Pins.tagPin m b i).term (Pins.clockPin m b i).term
    (Pins.leafPin m b i).term (.hole ())⟩

theorem exists_loop (m : Monitor X) (b : Bool) (i : Idx) :
    ∃ u : T X, u = cons (tag m b i) (zero m b i) (leaf m b i) u := by
  obtain ⟨v,h⟩ := guarded_exists [()] (by simp) (fun _ => loopPin m b i)
  refine ⟨v (),?_⟩
  conv => lhs; rw [h ()]
  rw [loopPin,Pin.val,cons]
  apply congrArg
  funext j
  simp only [four]
  split
  · rw [Pins.tagPin,Pin.term,Rational.eval,tag]
    congr 1; funext k; exact nomatch k
  · split
    · rw [Pins.clockPin,Pin.term,Rational.eval,zero]
      congr 1; funext k; exact nomatch k
    · split
      · rw [Pins.leafPin,Pin.term,Rational.eval,leaf]
        congr 1; funext k; exact nomatch k
      · rfl

noncomputable def loop (m : Monitor X) (b : Bool) (i : Idx) :=
  (exists_loop m b i).choose

theorem loop_eq (m : Monitor X) (b : Bool) (i : Idx) :
    loop m b i = cons (tag m b i) (zero m b i) (leaf m b i) (loop m b i) :=
  (exists_loop m b i).choose_spec

def Slot (l r : Q → T X) (a b : T X) := ∃ q, a = l q ∧ b = r q

theorem loop_pair {a b c d e f : T X} (hx : x = cons a b c x) (hy : y = cons d e f y)
    (tag : Slot l r a d) (clock : Slot l r b e) (payload : Slot l r c f) :
    Generated l r x y := by
  let R := fun u v => (u = x ∧ v = y) ∨ Slot l r u v
  refine ⟨R,.inl ⟨rfl,rfl⟩,?_⟩
  rintro u v (⟨rfl,rfl⟩|q)
  · refine .inr ⟨.cons,_,_,hx,hy,?_⟩
    intro i
    unfold R
    simp only [four]
    split
    · exact .inr tag
    · split
      · exact .inr clock
      · split
        · exact .inr payload
        · exact .inl ⟨rfl,rfl⟩
  · exact .inl q

/-- Every other slot keeps its original assignment. -/
def muted (b : Bool) : Slots X Empty → Pins.Form X (Wire X)
  | .inl q => nomatch q
  | .inr (m,.clock i j _) =>
    if b = m.flip then Pins.clockPin m false i else Pins.clockPin m true j
  | .inr (m,p) => Pins.pin stamp exit b m p

variable (v w : Val X) (m : Monitor X) (i j : Idx)

theorem idle_pair (edge : near i j) :
    orient m.flip (Generated (ports (muted false) v) (ports (muted true) w))
      (loop m false i) (loop m true j) := by
  cases eq : m.flip
  · exact loop_pair (loop_eq m false i) (loop_eq m true j)
      ⟨.inr (m,.tag i j edge),by simp [ports,muted,Pins.pin,swapIf,eq]; rfl,
        by simp [ports,muted,Pins.pin,swapIf,eq]; rfl⟩
      ⟨.inr (m,.clock i j edge),by simp [ports,muted,eq]; rfl,by simp [ports,muted,eq]; rfl⟩
      ⟨.inr (m,.payload i j edge),by simp [ports,muted,Pins.pin,swapIf,eq]; rfl,
        by simp [ports,muted,Pins.pin,swapIf,eq]; rfl⟩
  · exact loop_pair (loop_eq m true j) (loop_eq m false i)
      ⟨.inr (m,.tag i j edge),by simp [ports,muted,Pins.pin,swapIf,eq]; rfl,
        by simp [ports,muted,Pins.pin,swapIf,eq]; rfl⟩
      ⟨.inr (m,.clock i j edge),by simp [ports,muted,eq]; rfl,by simp [ports,muted,eq]; rfl⟩
      ⟨.inr (m,.payload i j edge),by simp [ports,muted,Pins.pin,swapIf,eq]; rfl,
        by simp [ports,muted,Pins.pin,swapIf,eq]; rfl⟩

noncomputable def cycle (d : X → T X) (m : Monitor X) : Trace X where
  tail := loop m false
  mid := loop m true
  stamp _ := atom
  exit _ := d m.watch

theorem unchecked (d : X → T X) :
    Complete (Generated (ports (muted false) v) (ports (muted true) w)) d d (cycle d) := by
  intro n
  refine ⟨⟨?_,?_,?_⟩,fun _ => ⟨.diagonal _,.diagonal _,.diagonal _,.diagonal _⟩⟩
  · intro a b h
    rw [start,cycle,← loop_eq]
    exact idle_pair v w n a b (.inl h)
  · intro a b h
    exact idle_pair v w n a b (.inr h)
  · intro a _
    unfold orient watch
    cases n.flip <;> exact Generated.diagonal _

end JCA.RationalTrees.Idle

namespace JCA.RationalTrees.Idle
open RationalReplay RationalWire

def names : Binary.Cover Unit := ⟨[()],fun _ => .head _⟩
def empty : Binary.Cover Empty := ⟨[],fun x => nomatch x⟩
def pins (_ : Bool) : PinsFor Unit Empty := Empty.elim

/-- The watched value equals a fork of two copies of itself. -/
def demand (_ : Bool) : System Unit (Empty ⊕ Unit) :=
  [⟨.hole (.inr ()),.node .fork (fun _ => .hole (.inr ()))⟩]

def altered :=
  Answer (roster names empty).items (muted false) (muted true)
    (output names false (demand false)) (output names true (demand true))

theorem row (b : Bool) (v : Val Unit) :
    Row (muted b) (output names b (demand b)) v ↔
      v (.inl ()) = fork (v (.inl ())) (v (.inl ())) ∧ Tests b v := by
  simp only [Row,Rational.Holds,output,List.forall_mem_append]
  apply and_congr
  · simp [liftBase,demand,Eqn.map,Pattern.sub,Function.comp_apply,Rational.eval,fork]
  · simp only [wiring,List.forall_mem_map,(checks names).complete,true_implies,
      Rational.eval_sub,Function.comp_apply,Rational.eval,Sum.elim_inr,Tests]
    exact ⟨fun h m t => h (m,t),fun h u => h _ _⟩

def unbounded (_ : Unit) : T Unit :=
  Rational.Tree.coiter (rank := arity (X := Unit))
    (fun _ : Unit => ⟨.fork,fun _ => ()⟩) [()] (by simp) ()

theorem unfold_unbounded : unbounded () = fork (unbounded ()) (unbounded ()) := by
  conv => lhs; rw [unbounded,Rational.Tree.unfold_coiter]
  simp only [fork,ite_self]
  rfl

theorem accepts : altered := by
  let d := unbounded
  let v := fill false d (cycle d)
  let w := fill true d (cycle d)
  apply converse_generated (roster names empty).items (internals names).items
    (roster names empty).complete (internals names).complete (v := v) (w := w)
  · exact (row _ _).mpr ⟨unfold_unbounded,tests_fill d (cycle d) _⟩
  · exact (row _ _).mpr ⟨unfold_unbounded,tests_fill d (cycle d) _⟩
  · exact fill_related d d (cycle d) (fun _ => .diagonal _) (unchecked v w d)

private theorem no_shape (t : Shape) :
    (t.plain : T Unit) ≠ fork t.plain t.plain := by
  induction t with
  | bud => intro e; cases headEq e
  | fork l r ih _ =>
    intro e
    have smaller := (fork_inj e).1
    apply ih
    rw [smaller]
    exact e

theorem rejects : ¬ compile names empty pins demand := by
  intro h
  have ok : Admissible pins :=
    ⟨fun q => q.elim,fun _ _ q => q.elim,fun _ _ {q} => q.elim⟩
  obtain ⟨v,w,finite,_,sat,_,_⟩ := read (detects _) ok h
  obtain ⟨t,eq⟩ := has_shape (finite ())
  have bad : v () = fork (v ()) (v ()) := by
    have yes := sat _ (.head _)
    simpa [demand,Rational.eval,fork] using yes
  rw [← eq] at bad
  exact no_shape _ bad

end JCA.RationalTrees.Idle
