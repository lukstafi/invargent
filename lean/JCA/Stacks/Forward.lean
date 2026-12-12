import JCA.Stacks.Program

namespace JCA.Stacks

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A))

theorem lift (i : Fin M.length) {x y} (h : Counter.Run ((M.get i).op.rules c) x y) :
    Counter.Run (compile c M) (Orient.place (M.get i).side (State.inside i) x)
      (Orient.place (M.get i).side (State.inside i) y) := by
  induction h with
  | refl => exact .refl _
  | cons one _ ih =>
    obtain ⟨r,mem,p⟩ := one
    refine .cons ?_ ih
    exact ⟨localEdge c M i r,(generated c M _).mpr ⟨i,.inr (.inr ⟨r,mem,rfl⟩)⟩,
      Orient.step _ _ p⟩

variable {x y : Config Q A}

theorem one (h : Step M x y) :
    Counter.Run (compile c M) (encode c M x) (encode c M y) := by
  obtain ⟨e,m,xs,ys,t,rfl,rfl,act⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  rw [Orient.oriented,Orient.oriented]
  obtain ⟨test,path⟩ := (M.get i).op.path c act (c.pack t)
  refine .cons ?_ ((lift c M i path).trans (.cons ?_ (.refl _)))
  · refine ⟨entry c M i,(generated c M _).mpr ⟨i,.inl rfl⟩,?_⟩
    exact Orient.perform test rfl ⟨rfl,rfl⟩
  · refine ⟨leave c M i,(generated c M _).mpr ⟨i,.inr (.inl rfl)⟩,?_⟩
    exact Orient.perform rfl rfl ⟨rfl,rfl⟩

theorem forward (h : Run M x y) :
    Counter.Run (compile c M) (encode c M x) (encode c M y) := by
  induction h with
  | refl => exact .refl _
  | cons s _ ih => exact (one c M s).trans ih

end JCA.Stacks
