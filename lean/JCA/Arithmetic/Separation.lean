import JCA.Arithmetic.Facets
import JCA.Arithmetic.Encoding

namespace JCA.Arithmetic

/-- Private rationals may use any common refinement of the public denominator.
    For example a public integer and a private half use t = 2. -/
def Project (m : Nat) : Public := fun d z x =>
  ∃ t : Int, 0 < t ∧ ∃ w, Holds (value (t*d) (t*z) (t*x) w) (rows m)

theorem cap_scale (N : Nat) (d z x : Int) {t : Int} (pos : 0 < t) :
    Capped N (t*d) (t*z) (t*x) ↔ Capped N d z x := by
  rw [← public_exact]
  exact admits_scale _ _ _ _ pos

theorem projected (m : Nat) : Project m = Capped (2^m) := by
  funext d z x
  apply propext
  constructor
  · rintro ⟨t,pos,w⟩
    exact (cap_scale _ _ _ _ pos).mp ((rows_project ..).mp w)
  · intro cap
    exact ⟨1,by decide,(rows_project ..).mpr ((cap_scale _ _ _ _ (by decide)).mpr cap)⟩

theorem representation_independent {P : Public}
    (homogeneous : ∀ d z x t, 0 < t → (P (t*d) (t*z) (t*x) ↔ P d z x))
    {d z x e u v : Int} (pos : 0 < d) (pos' : 0 < e) (sameZ : e*z = d*u) (sameX : e*x = d*v) :
    P d z x ↔ P e u v := by
  rw [← homogeneous d z x e pos', sameZ, sameX, Int.mul_comm e d, homogeneous _ _ _ _ pos]

theorem project_child (m : Nat) {d z x : Int} (pos : 0 < d) (p : Project m d z x) :
    Holds (value d (z-d) (x-z-z+d) (tight m d (z-d))) (rows m) := by
  rw [projected] at p
  exact rows_child ((rows_spec ..).mpr (Opened.complete p)) pos

/-- One caller, a lower bound on every public typing, and one explicit
    lift using m private coordinates. -/
theorem separation (m : Nat) :
    (∀ rs, Typing (Admits rs) → Covers (Admits rs) (2^m) →
      ∃ qs : List Row, (2^m + 2)/2 ≤ qs.length ∧
        qs.Pairwise (fun r s => ¬ SameLine r s) ∧
        ∀ q ∈ qs, q ∈ rs ∧ Facet (Admits rs) q ∧ 0 < q.b) ∧
    Typing (Project m) ∧ Covers (Project m) (2^m) ∧
    (rows m).length = 2*m+3 ∧
    (Encoding.encode m (rows m)).length = m+1+((3*m+5)*(12*m+7)+2*(2*m+3)+1) := by
  rw [projected]
  exact ⟨fun _ t h => public_facets t h,capped_typing _,capped_covers _,
    (rows_size m).1, Encoding.quadratic_size m⟩

end JCA.Arithmetic
