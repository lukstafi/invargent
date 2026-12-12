import JCA.OffsetRun.CoupledCover
import JCA.Offsets.Reduction

namespace JCA.OffsetRun.Coupled
open Offsets Wire Words
variable {S A : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (gs : Fin k → Gate A (Fin m))

/-- A product's low datum is the left factor. Every other slot
    can use its own output as the high value of its Z coordinate. -/
def source : Fin (m+k) → Fin (m+k) :=
  Fin.addCases (Fin.castAdd k) fun j =>
    match gs j with
    | .product x _ _ => Fin.castAdd k x
    | _ => Fin.natAdd m j

def glue (rank : S → Nat) : Clause rank (m+k) :=
  (LowerRun.indices (m+k)).map fun i => ⟨.hole (z i),.hole (y (source gs i))⟩

theorem glue_iff (v : Wire (m+k) → Tree rank) :
    Holds (glue gs rank) v ↔ ∀ i, v (z i) = v (y (source gs i)) := by
  simp only [glue,Holds,List.forall_mem_map,LowerRun.covered,forall_const,Pattern.eval]

theorem low_same {a} (ok : Holds (checks s gs) a) (i : Fin (m+k)) :
    a (z i) = a (z (source gs i)) := by
  refine Fin.addCases (fun x => ?_) (fun j => ?_) i
  · simp [source]
  · have h := (Offsets.checks_iff ..).mp ok j
    cases e : gs j <;> simp [source,e,test,data,Pattern.eval] at h ⊢
    exact h

theorem forward (w : Labels (m+k)) (l : Fin m → Nat) (ok : ∀ j, arithmetic l (gs j)) :
    HasAnswer (preBy s w (glue gs rank ++ sample s gs)) (post s (checks s gs)) := by
  let a : Fin (m+k) → Nat := Fin.addCases l fun j => lhs l (gs j)
  let b : Fin (m+k) → Nat := Fin.addCases (fun _ => 0) fun j => rhs l (gs j)
  apply encodeBy s a b w
  · rw [Offsets.checks_iff]
    intro j
    have hj := ok j
    cases e : gs j <;>
      simp [e,test,data,small,play,model,arithmetic,a,lhs,Pattern.eval,letter] at hj ⊢
    · rw [hj]; rfl
    · rw [hj]
    · rw [hj]
  · rw [both,glue_iff,sample_iff]
    refine ⟨fun i => ?_,fun i => ?_,fun j => ?_⟩
    · refine Fin.addCases (fun x => ?_) (fun j => ?_) i
      · simp [source,largeBy,play,model,a,b,Pattern.eval]
      · cases e : gs j <;> simp [source,e,largeBy,play,model,a,b,lhs,rhs,Pattern.eval]
    · simp only [largeBy,play,model,Pattern.eval_lift,b,Fin.addCases_left]; rfl
    · have hj := ok j
      cases e : gs j <;>
        simp [e,link,Holds,largeBy,play,model,a,b,lhs,rhs,arithmetic,Pattern.eval] at hj ⊢
      rw [hj]

theorem backward (mono : Monadic.Mono rank) (w : Labels (m+k)) (pos : ∀ i j, 0 < w i j)
    (fits : Fits w)
    (ok : HasAnswer (preBy s w (glue gs rank ++ sample s gs)) (post s (checks s gs))) :
    ∃ l, ∀ j, arithmetic l (gs j) := by
  obtain ⟨B,E,ans⟩ := ok
  obtain ⟨a,sat,d⟩ := (ans false).1
  obtain ⟨b,lo,both',all⟩ := coverage s pos mono ans sat d
  obtain ⟨ties,hi⟩ := (both ..).mp both'
  have eq := (glue_iff gs _).mp ties
  refine ⟨_,arithmetic_of s gs lo hi (fun i => ?_)⟩
  let Y (x) := change (a (z x)) (b (y x))
  suffices change s.base (b (h i)) = Y i by
    simp only [Y,change,base_size] at this
    omega
  apply fits i _ Y
  intro j
  rcases all i j with ⟨x,e⟩ | r
  · exact .inl ⟨source gs x,by rw [e,low_same s gs lo x,eq]⟩
  · exact .inr r

end JCA.OffsetRun.Coupled
