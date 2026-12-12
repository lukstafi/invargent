import JCA.Tandem.Diagonal

namespace JCA.Tandem.Series
open Words Pattern Certificate
variable {S H B : Type} {rank : S → Nat} {n : Nat} {s : Signature rank}
    (mono : Monadic.Mono rank) {P : Place (n+1) → Pattern rank H}
    {E : Constraint rank (Place (n+1) ⊕ B)}

def Plain (s : Signature rank) (n : Nat) (R : Relation rank (Place (n+1))) :=
  Answers (Growth.pre s (fun _ => 1) (exampleRow s n)) (Growth.post s (fun _ => 1)) R

def Pair (s : Signature rank) (n : Nat) (R : Relation rank (Place (n+1))) :=
  Answers (D (exampleRow s n)) (C s (n+1)) R

theorem plain_read (ok : Plain s n (inst P)) (mono : Monadic.Mono rank) :
    ∃ p w f, Reading P s p w f := by
  obtain ⟨p,mark,t⟩ := Growth.probe s (fun _ => 1) (fun _ => by simp)
    (fun _ _ _ => by simp) ok
  obtain ⟨f,a⟩ := Classical.skolem.mp (t.read mono)
  obtain ⟨w,h⟩ := Classical.skolem.mp a
  exact ⟨p,w,f,mark,fun i => (h i).2.2,fun i => (h i).2.1⟩

include mono

theorem compelled (ok : Pair s n (inst P)) (read : ∃ p w f, Reading P s p w f) :
    inst P = family s (word s n) := by
  obtain ⟨p,w,f,r⟩ := read
  have sample := (ok true).1
  obtain ⟨_,inj⟩ := r.driven sample
  obtain ⟨eq,diag⟩ := r.order sample mono ok
  rw [← eq,← realize s w inj]
  apply congrArg inst
  funext j
  rcases places j with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    simp [model,r.data,r.bare,r.out,diag]

theorem unique (ok : Plain s n (projects E) ∨ (Valid input E ∧ Pair s n (projects E))) :
    projects E = family s (word s n) := by
  have pair : Pair s n (projects E) := ok.elim (fun t b => t (some b)) And.right
  obtain ⟨_,sat,_⟩ := (pair true).1
  obtain ⟨Q,pres⟩ := presents_of_sat sat
  rw [pres.eq] at pair ⊢
  apply compelled mono pair
  rcases ok with three|⟨legal,_⟩
  · rw [pres.eq] at three
    exact plain_read three mono
  · have scope := presentation_criterion input Q (alphabet s)
    have fresh := scope.2.mp (scope.1.mp ⟨_,_,pres,legal⟩)
    obtain ⟨w,p,_,rfl⟩ := canonical s mono fresh pair
    exact ⟨p,w,id,by constructor <;> simp [model]⟩

theorem forced_graph (ok : Plain s n (projects E) ∨ (Valid input E ∧ Pair s n (projects E)))
    {nodes : List (Pattern rank (Place (n+1) ⊕ B))}
    (closed : Closed nodes) (written : Contains nodes E) :
    2^n + 1 ≤ (nodes.filter built).length := by
  have eq := unique mono ok
  have yes : ∃ g, projects E g := by
    rw [eq]
    exact ⟨_,points s _ (fun _ => s.base)⟩
  refine Nat.le_trans (Direct.Doubling.required_depth s n)
    (projected_depth (alphabet s) closed written yes (x := z (Fin.last n)) ?_)
  intro g h
  rw [eq] at h
  exact (h (Fin.last n)).1

end JCA.Tandem.Series
