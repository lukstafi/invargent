import JCA.Stacks.Trace

namespace JCA.Stacks
open Orient

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A)) (initial : Config Q A)
  {x y : Counter.Config (Control c M)}

theorem trace_entry (i : Fin M.length) (h : (entry c M i).Step x y)
    (before : Trace c M initial x) : Trace c M initial y := by
  obtain ⟨a,b,t,u,v,w,rfl,rfl,ga,gb,gt⟩ := recover h
  rw [trace_main] at before
  rw [trace_inside]
  obtain rfl : u = a := (M.get i).op.guard_eq ga
  obtain rfl : v = b := gb
  obtain ⟨rfl,rfl⟩ : t = 0 ∧ w = 0 := gt
  obtain ⟨_,xs,ys,r,rfl,rfl⟩ := before
  exact ⟨xs,ys,r,rfl,ga,rfl⟩

theorem trace_leave (i : Fin M.length) (h : (leave c M i).Step x y)
    (before : Trace c M initial x) : Trace c M initial y := by
  obtain ⟨a,b,t,u,v,w,rfl,rfl,ga,gb,gt⟩ := recover h
  rw [trace_inside] at before
  rw [trace_main]
  obtain rfl : u = a := ga
  obtain rfl : v = b := gb
  obtain ⟨rfl,rfl⟩ : t = 0 ∧ w = 0 := gt
  obtain ⟨xs,ys,r,other,test,pending⟩ := before
  obtain ⟨zs,act,out⟩ := (M.get i).op.read c test pending
  exact ⟨rfl,zs,ys,r.apply (Stacks.step (List.get_mem M i) ys act),out,other⟩

theorem trace_local (i : Fin M.length) (r : Counter.Edge (Block.Phase c.base))
    (mem : r ∈ (M.get i).op.rules c) (h : (localEdge c M i r).Step x y)
    (before : Trace c M initial x) : Trace c M initial y := by
  obtain ⟨a,b,t,u,v,w,rfl,rfl,ga,gb,gt⟩ := recover h
  rw [trace_inside] at before
  rw [trace_inside]
  have step : Counter.Step ((M.get i).op.rules c) ⟨r.src,a,b,t⟩ ⟨r.tgt,u,v,w⟩ :=
    ⟨r,mem,rfl,rfl,ga,gb,gt⟩
  obtain ⟨other,eq⟩ := (M.get i).op.preserved c step
  obtain ⟨xs,ys,path,passive,test,pending⟩ := before
  exact ⟨xs,ys,path,passive.trans other,test,pending.trans eq⟩

theorem trace_step (h : Counter.Step (compile c M) x y)
    (before : Trace c M initial x) : Trace c M initial y := by
  obtain ⟨e,mem,p⟩ := h
  obtain ⟨i,rfl | rfl | ⟨r,m,rfl⟩⟩ := (generated c M e).mp mem
  · exact trace_entry c M initial i p before
  · exact trace_leave c M initial i p before
  · exact trace_local c M initial i r m p before

end JCA.Stacks
