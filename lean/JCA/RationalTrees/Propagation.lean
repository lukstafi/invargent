import JCA.RationalTrees.Tag

namespace JCA.RationalTrees
variable {X : Type} {m : Monitor X} {b : Bool} {i j k : Idx}
    {tr : Monitor X → Trace X} {h d : Nat}
    {p q t u x y z w : T X}

def entry (m : Monitor X) (b : Bool) (i : Idx) (h : Nat) (p t : T X) :=
  cons (tag m b i) (time m b i h) p t

/-- An edge between two actual cells must match every component.
    A stop port would have a terminator on one side. -/
theorem peel (rel : Related tr (entry m b i h p t) (cons x y z w)) :
    Related tr (tag m b i) x ∧ Related tr (time m b i h) y ∧
    Related tr p z ∧ Related tr t w := by
  rcases cons_step rel with ⟨_,eq,_⟩ | ⟨_,_,_,_,eq,parts⟩
  · cases headEq eq
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := cons_inj eq
    exact parts

theorem advance_pair (ne : i ≠ k)
    (common : ∀ a, next b i a → next b k a → a = j)
    (expected : ∀ r, moves b i j h r → r = d)
    (closed : b = true → ¬ bridge k)
    (left : Related tr (entry m b i h p t) w)
    (right : Related tr (entry m b k h q u) w)
    (a : Pure m b i p) (c : Pure m b k q) :
    (b = true ∧ p = (tr m).exit i) ∨
      ∃ s v, Pure m (!b) j s ∧ w = entry m (!b) j d s v := by
  rcases cons_step left with ⟨eq,_,stop⟩ | ⟨_,_,s,v,rfl,la,lb,lc,_⟩
  · exact .inl ⟨eq,stop⟩
  · obtain ⟨ra,rb,rc,_⟩ := peel right
    have aa := tag_pair ne common la ra
    have bb := clock_pair ne common expected lb rb
    exact .inr ⟨s,v,payload_pair ne common closed a c lc rc,by rw [aa,bb]; rfl⟩

def Hit (tr : Monitor X → Trace X) (m : Monitor X) :=
  ∃ j, bridge j ∧ Pure m true j ((tr m).exit j)

/-- A layer of sixteen initial-side lists. The intermediate lists
    advance the clock, then agree with the tails on the new time. -/
structure Layer (tr : Monitor X → Trace X) (m : Monitor X) (h : Nat)
    (data tail mid : Idx → T X) : Prop where
  colour : ∀ i, Pure m false i (data i)
  up : ∀ i j, up i j → Related tr (entry m false i h (data i) (tail i)) (mid j)
  down : ∀ i j, down i j → Related tr (tail i) (mid j)

namespace Layer
variable {data tail mid : Idx → T X} (state : Layer tr m h data tail mid)
include state

theorem middle (j : Idx) :
    ∃ q u, Pure m true j q ∧ mid j = entry m true j (h+1) q u := by
  obtain ⟨i,k,ne,ij,kj,common⟩ := up_pair j
  have expected (r) (e : moves false i j h r) : r = h+1 := by
    change advance i j h r at e
    exact e.elim And.right (fun a => (up_ne_down ij a.1).elim)
  have stable : false = true → ¬ bridge k := fun e => nomatch e
  rcases advance_pair (b := false) ne common expected stable (state.up i j ij) (state.up k j kj)
      (state.colour i) (state.colour k) with ⟨bad,_⟩ | ok
  · contradiction
  · exact ok

theorem following (no : ¬ Hit tr m) (i : Idx) :
    ∃ q u, Pure m false i q ∧ tail i = entry m false i (h+1) q u := by
  obtain ⟨j,k,ne,ij,ik,br,noBr,common⟩ := down_pair i
  obtain ⟨p,t,a,ep⟩ := state.middle j
  obtain ⟨q,u,c,eq⟩ := state.middle k
  have expected (r) (e : moves true j i (h+1) r) : r = h+1 := by
    change advance i j r (h+1) at e
    exact e.elim (fun a => (up_ne_down a.1 ij).elim) (fun a => a.2.symm)
  have left := (state.down i j ij).symm
  have right := (state.down i k ik).symm
  rw [ep] at left; rw [eq] at right
  rcases advance_pair (b := true) ne common expected (fun _ => noBr) left right a c with ⟨_,hit⟩ | ok
  · exact (no ⟨j,br,hit ▸ a⟩).elim
  · exact ok

theorem next_layer (no : ¬ Hit tr m) :
    ∃ q u z, Layer tr m (h+1) q u z ∧
      ∀ i, tail i = entry m false i (h+1) (q i) (u i) := by
  obtain ⟨q,hq⟩ := Classical.skolem.mp (state.following no)
  obtain ⟨u,hu⟩ := Classical.skolem.mp hq
  obtain ⟨v,hv⟩ := Classical.skolem.mp state.middle
  obtain ⟨z,hz⟩ := Classical.skolem.mp hv
  refine ⟨q,u,z,⟨fun i => (hu i).1,?_,?_⟩,fun i => (hu i).2⟩
  · intro i j ij
    have edge := state.up i j ij
    rw [(hz j).2] at edge
    rw [← (hu i).2]
    exact (peel edge).2.2.2
  · intro i j ij
    have edge := state.down i j ij
    rw [(hu i).2,(hz j).2] at edge
    exact (peel edge).2.2.2

end Layer
end JCA.RationalTrees
