import JCA.OffsetRun.Frequency

namespace JCA.OffsetRun.Average
variable {n r M : Nat}

/-- Shift one row of at least M distinct short offsets to hit at
    least the average number of points still uncovered. -/
theorem shift (pos : 0 < r) (as bs : List Nat) (left : ∀ a ∈ as, a < r)
    (right : ∀ b ∈ bs, b < r) (nd : bs.Nodup) (size : M ≤ bs.length) :
    ∃ (z : Int) (cs : List Nat), cs ⊆ as ∧
      (∀ a ∈ as, a ∈ cs ∨ ∃ b ∈ bs, (a : Int) = z + b) ∧
      as.length*M + 2*r*cs.length ≤ 2*r*as.length := by
  have bound (d) (h : d ∈ pairs r as bs) : d < 2*r := by
    obtain ⟨a,m,e⟩ := List.mem_flatMap.mp h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp e
    have := left a m
    omega
  obtain ⟨d,h⟩ := frequency (by omega) _ bound
  refine ⟨(d : Int)-r,rest r d as bs,List.filter_sublist.subset,?_,?_⟩
  · intro a m
    by_cases e : d ∈ offsets r a bs
    · obtain ⟨b,hb,hb'⟩ := List.mem_map.mp e
      have := right b hb
      change a+r-b = d at hb'
      exact .inr ⟨b,hb,by omega⟩
    · exact .inl (by simp [rest,m,e])
  · rw [pair_length] at h
    have eq := congrArg (fun t => 2*r*t) (survived d as bs nd right)
    simp only [Nat.mul_add] at eq
    have := Nat.mul_le_mul_left as.length size
    omega

/-- The final residue is no larger than the target seen at each
    intermediate step. Charge its size once for every translated row. -/
theorem many (pos : 0 < r) (B : Fin n → List Nat) (xs : List (Fin n)) (nd : xs.Nodup)
    (good : ∀ i ∈ xs, (∀ b ∈ B i, b < r) ∧ (B i).Nodup ∧ M ≤ (B i).length)
    (as : List Nat) (left : ∀ a ∈ as, a < r) :
    ∃ (Y : Fin n → Int) (cs : List Nat), cs ⊆ as ∧ (∀ i, i ∉ xs → Y i = 1) ∧
      (∀ a ∈ as, a ∈ cs ∨ ∃ i ∈ xs, ∃ b ∈ B i, (a : Int) = Y i + b) ∧
      cs.length*M*xs.length + 2*r*cs.length ≤ 2*r*as.length := by
  induction xs generalizing as with
  | nil => exact ⟨fun _ => 1,as,List.Subset.refl _,fun _ _ => rfl,fun _ m => .inl m,by simp⟩
  | cons i xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨small,uniq,count⟩ := good i (.head _)
    obtain ⟨z,bs,sub,one,le⟩ := shift pos as (B i) left small uniq count
    obtain ⟨Y,cs,sub',miss,all,h⟩ := ih tail (fun j m => good j (.tail _ m)) bs
      (fun a m => left a (sub m))
    refine ⟨fun j => if j = i then z else Y j,cs,fun _ m => sub (sub' m),?_,?_,?_⟩
    · intro j m
      simp only [List.mem_cons,not_or] at m
      simp only [if_neg m.1,miss j m.2]
    · intro a m
      rcases one a m with t|⟨b,hb,e⟩
      · rcases all a t with h|⟨j,mj,b,hb,e⟩
        · exact .inl h
        · exact .inr ⟨j,.tail _ mj,b,hb,by simpa only [if_neg (show j ≠ i from fun eq => ne (eq ▸ mj))] using e⟩
      · exact .inr ⟨i,.head _,b,hb,by simpa only [if_pos rfl] using e⟩
    · rw [List.length_cons,Nat.mul_succ]
      have less : cs.length*M ≤ as.length*M := by
        have u := Nat.le_trans (Nat.le_add_left _ _) h
        have s := Nat.le_trans (Nat.le_add_left _ _) le
        exact Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_left (Nat.le_trans u s) (by omega))
      omega

end JCA.OffsetRun.Average
