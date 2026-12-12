import JCA.Stacks.Walk

namespace JCA.Stacks

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A))

theorem private_walk (i : Fin M.length) {x y k}
    (h : Path (Counter.Step ((M.get i).op.rules c)) k x y) :
    Walk c M 0 k (Orient.place (M.get i).side (State.inside i) x)
      (Orient.place (M.get i).side (State.inside i) y) := by
  induction h with
  | refl => exact .refl _
  | @cons x y z k one _ ih =>
    obtain ⟨r,mem,p⟩ := one
    refine .cons (x := Orient.place (M.get i).side (State.inside i) x) ?_ ih
    exact ⟨localEdge c M i r,(generated c M _).mpr ⟨i,.inr (.inr ⟨r,mem,rfl⟩)⟩,
      Orient.step _ _ p⟩

theorem command_walk {e} (m : e ∈ M) {xs ys} (t : List A) (act : e.op.Step xs ys) :
    Walk c M 1 (e.op.cost c (c.pack xs) (c.pack ys))
      (encode c M (atSide e.side e.src xs t)) (encode c M (atSide e.side e.tgt ys t)) := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  rw [Orient.oriented,Orient.oriented]
  obtain ⟨test,path⟩ := (M.get i).op.path c act (c.pack t)
  obtain ⟨k,p⟩ := counter_count path
  have cost : (M.get i).op.cost c (c.pack xs) (c.pack ys) = k+2 := by
    have eq := Op.elapsed c (M.get i).op p
    have := (M.get i).op.cost_eq c (c.pack xs) (c.pack ys)
    dsimp only at eq
    omega
  rw [cost]
  refine .cons (x := Orient.pose (M.get i).side (.main (M.get i).src) (c.pack xs) (c.pack t) 0)
    ?_ ((private_walk c M i p).trans (.cons ?_ (.refl _)))
  · refine ⟨entry c M i,(generated c M _).mpr ⟨i,.inl rfl⟩,?_⟩
    exact Orient.perform test rfl ⟨rfl,rfl⟩
  · refine ⟨leave c M i,(generated c M _).mpr ⟨i,.inr (.inl rfl)⟩,?_⟩
    exact Orient.perform rfl rfl ⟨rfl,rfl⟩

theorem Weighted.walk {c : Codec A} {M : List (Edge Q A)} {n k x y}
    (p : Weighted c M n k x y) : Walk c M n k (encode c M x) (encode c M y) := by
  induction p with
  | refl => exact .refl _
  | next _ m act ih => exact ih.trans (command_walk c M m _ act)

end JCA.Stacks
