import InvarGenT.Linear.Presburger
import InvarGenT.Linear.Branches

namespace InvarGenT.Linear.Presburger
open Indexed Symbolic Symbolic.SortModel

private def InFragment (q : Query integers.language) :=
  q.premises.all eligible ∧ supported q.goal

private def Ready (b : Batch integers.language) :=
  b.leaves.all eligible ∧ ∀ q ∈ b.rest, InFragment q

private theorem conj_ready {as : List Atom} (h : as.all eligible) :
    supported (Form.conj (L := integers.language) (as.map Form.atom)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha,hs⟩ := Bool.and_eq_true _ _ |>.mp h
    exact (Bool.and_eq_true _ _).mpr ⟨ha,ih hs⟩

private theorem emit_ready {b : Batch integers.language} (h : Ready b)
    (xs : List Name) {ps : List integers.language.Atom} (pre : ps.all eligible) :
    ∀ q ∈ b.emit xs ps, InFragment q := by
  unfold Batch.emit
  split
  · exact h.2
  · exact List.forall_mem_cons.mpr ⟨⟨pre,conj_ready h.1⟩,h.2⟩

private theorem split_ready {p : Indexed.F} (h : supported p) (xs : List Name)
    {ps : List integers.language.Atom} (pre : ps.all eligible) : Ready (splitAt xs ps p) := by
  induction p generalizing xs ps with
  | top => simp [splitAt,Ready]
  | atom => exact ⟨by simpa [splitAt,supported] using h,by simp [splitAt]⟩
  | and p q ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨a,b⟩ := ih l xs pre
    obtain ⟨c,d⟩ := jh r xs pre
    simp only [splitAt,Batch.combine,Ready,List.all_append,List.forall_mem_append]
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨a,c⟩,b,d⟩
  | imp as p ih =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp h
    have both : (ps ++ as).all eligible := by
      rw [List.all_append]; exact (Bool.and_eq_true ..).mpr ⟨pre,l⟩
    exact ⟨rfl,emit_ready (ih r xs both) xs both⟩
  | all ys p ih => exact ⟨rfl,emit_ready (ih h _ pre) _ pre⟩
  | ex ys p | satEx ys p =>
    exact ⟨rfl,List.forall_mem_cons.mpr ⟨⟨pre,h⟩,by simp⟩⟩

private theorem route_ready (k : Constants integers.language)
    {q : Query integers.language} (h : InFragment q) : supported (body (route k q)) := by
  have counter : supported (body (.counter q)) := (Bool.and_eq_true _ _).mpr h
  obtain ⟨us,ps,g⟩ := q
  cases us with
  | cons => exact counter
  | nil =>
    cases ps with
    | cons => exact counter
    | nil =>
      cases g with
      | ex xs p | satEx xs p =>
        simp only [route]
        split
        · exact h.2
        · exact counter
      | _ => exact counter

theorem passes_iff {r : Req} (h : supported (body r)) : passes solve r ↔ r.Pass := by
  cases r with
  | counter => exact beq_iff_eq.trans (correct h).2
  | model => exact beq_iff_eq.trans (correct h).1

theorem check_iff {p : Indexed.F} (h : supported p) (k : Constants integers.language) :
    check k solve p ↔ Safe [] p ∧ ∀ ρ, Indexed.valid ρ p := by
  constructor
  · intro ok
    exact ⟨(fresh_iff ..).mp ((Bool.and_eq_true ..).mp ok).1,Symbolic.sound trusted ok ()⟩
  · rintro ⟨safe,yes⟩
    refine (Bool.and_eq_true _ _).mpr ⟨(fresh_iff ..).mpr safe,
      List.all_eq_true.mpr (fun q m => ?_)⟩
    have ready := emit_ready (split_ready h [] (ps := []) rfl) [] (ps := []) rfl q m
    apply (passes_iff (route_ready k ready)).mpr
    apply (route_iff k () _).mpr
    intro w
    cases w
    exact (split_iff (L := integers.language) () safe).mpr yes q m

private theorem strengthen_ready {p : Indexed.F} (h : supported p) (needs : Name → Bool) :
    supported (strengthen needs p) := by
  induction p with
  | and p q ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    exact (Bool.and_eq_true _ _).mpr ⟨ih a,jh b⟩
  | imp ps p ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    exact (Bool.and_eq_true _ _).mpr ⟨a,ih b⟩
  | all xs p ih | ex xs p ih => exact ih h
  | _ => exact h

theorem diagnose_iff {p : Indexed.F} {n : Nat} (h : supported (prepare n p)) (terms : Bool) :
    diagnose solve n terms p ↔
      Safe [] (prepare n p) ∧ (∀ ρ, Indexed.valid ρ p) ∧
        (terms → Safe [] (strengthen (fun _ => true) (prepare n p)) ∧
          ∀ ρ, Indexed.valid ρ (strengthen (fun _ => true) (prepare n p))) := by
  have prepared (ρ : Val) : Indexed.valid ρ (prepare n p) ↔ Indexed.valid ρ p :=
    prepare_iff (M := integers) n p () ρ
  cases terms <;> simp [diagnose,check_iff h,check_iff (strengthen_ready h _),
    prepared,and_assoc]

theorem run_iff {p : Indexed.F} {n : Nat} (h : supported (prepare n p)) :
    Indexed.run solve n p ↔ Safe [] (prepare n p) ∧ ∀ ρ, Indexed.valid ρ p := by
  simpa using diagnose_iff h false

/-- Try the inexpensive pipeline first. Direct quantifier elimination
    also handles formulas whose shadowing prevents splitting. -/
def verify (n : Nat) (p : Indexed.F) :=
  Indexed.run piecewise n p || passes solve (.counter ⟨[],[],p⟩)

theorem verify_sound {n : Nat} {p : Indexed.F} (ok : verify n p) (ρ : Val) :
    Indexed.valid ρ p := by
  rcases (Bool.or_eq_true ..).mp ok with fast | exactProof
  · exact Indexed.checked piecewise_trusted fast ρ
  · exact (counter_iff _).mp (Symbolic.accepted trusted exactProof) () ρ (by simp [atoms])

theorem verify_iff {p : Indexed.F} (h : supported p) (n : Nat) :
    verify n p ↔ ∀ ρ, Indexed.valid ρ p := by
  refine ⟨verify_sound,fun yes => (Bool.or_eq_true ..).mpr (Or.inr ?_)⟩
  apply (passes_iff (r := .counter ⟨[],[],p⟩) (by simpa [body,supported] using h)).mpr
  apply (counter_iff _).mpr
  intro w ρ _
  cases w
  exact yes ρ

end InvarGenT.Linear.Presburger
