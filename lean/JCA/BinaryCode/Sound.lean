import JCA.BinaryCode.Modes

namespace JCA.BinaryCode
open RationalReplay

private theorem generated_right {Q : Type} {l u : Q → B} {f : Bool}
    {xs ys : Fin (bit f) → B} (h : ∀ i, Generated l u (xs i) (ys i)) :
    Generated l u (right (Rational.Tree.node f xs)) (right (Rational.Tree.node f ys)) := by
  cases f with
  | false =>
    have eq : xs = ys := funext (fun i => nomatch i)
    rw [eq]
    exact .diagonal _
  | true =>
    rw [Parse.fork_eta,Parse.fork_eta,right_fork,right_fork]
    exact h _

namespace Code
variable {S Q X : Type} {r : S → Nat} (K : Code r)
    {l u : Q → Pin r X} (opp : ∀ q, K.stop (l q).head ≠ K.stop (u q).head)
    (v w : X → B)

include opp in
/-- Each synchronized scan returns a source slot, or the two scans
    expose one common constructor and a new pair at each child. -/
theorem scan_sync {k n : Nat} (endAt : k+n = K.size) {x y : B}
    (h : Generated (ports (K.side l u) v) (ports (K.side u l) w) x y) :
    (∃ q, render K.decode (K.scan k n x) = ports l (K.decode ∘ v) q ∧
      render K.decode (K.scan k n y) = ports u (K.decode ∘ w) q) ∨
    Paired (Generated (ports (K.side l u) v) (ports (K.side u l) w))
      (K.scan k n x) (K.scan k n y) := by
  have ok := K.safe opp v w
  induction n generalizing k x y with
  | zero => exact .inr (K.readBody_sync ok h)
  | succ n ih =>
    rcases h.cases with ⟨q,rfl,rfl⟩ | ⟨f,xs,ys,rfl,rfl,each⟩
    · have eq := K.mode_swap (opp q)
      by_cases hit : k = K.mode (l q) (u q)
      · have rem : n+1 = K.size-k := by omega
        rw [rem]
        left
        refine ⟨q,?_,?_⟩
        · rw [hit]; exact K.scan_hit _ _ _
        · rw [hit,eq]; exact K.scan_hit _ _ _
      · have miss : k ≠ K.mode (u q) (l q) := fun e => hit (e.trans eq.symm)
        right
        unfold ports side
        rw [K.scan_miss _ _ _ endAt hit,K.scan_miss _ _ _ endAt miss]
        exact K.paired_fallback _ _
    · rcases peel_sync ok (generated_right each) k with ⟨a,b⟩ | ⟨s,t,a,b,h⟩
      · right
        rw [scan,scan,a,b]
        exact K.paired_fallback _ _
      · rw [scan,scan,a,b]
        exact ih (by omega : k+1+n = K.size) h

include opp in
/-- Coinduction uses pairs of decoded subtrees as its relation.
    A single synchronization argument handles finite and cyclic inputs. -/
theorem generated {x y : B}
    (h : Generated (ports (K.side l u) v) (ports (K.side u l) w) x y) :
    Generated (ports l (K.decode ∘ v)) (ports u (K.decode ∘ w)) (K.decode x) (K.decode y) := by
  let G := Generated (ports (K.side l u) v) (ports (K.side u l) w)
  let R := fun a b => ∃ x y, G x y ∧ a = K.decode x ∧ b = K.decode y
  refine ⟨R,⟨x,y,h,rfl,rfl⟩,?_⟩
  rintro _ _ ⟨s,t,p,rfl,rfl⟩
  have sync := K.scan_sync opp v w (Nat.zero_add _) p
  rw [decode_eq,decode_eq]
  rcases sync with slot | common
  · exact .inl slot
  · right
    generalize K.scan 0 K.size s = left at *
    generalize K.scan 0 K.size t = right at *
    cases common with
    | node f xs ys rel =>
      exact ⟨f,_,_,rfl,rfl,fun i => ⟨_,_,rel i,rfl,rfl⟩⟩

include opp in
theorem backward {C D : Constraint r (Q ⊕ X)}
    (h : Joint (K.side l u) (K.side u l) (K.out l C) (K.out u D)) : Joint l u C D := by
  obtain ⟨v,w,a,b,each⟩ := h
  exact ⟨K.decode ∘ v,K.decode ∘ w,K.row _ _ _ a,K.row _ _ _ b,
    fun x => K.generated opp v w (each x)⟩

end Code
end JCA.BinaryCode
