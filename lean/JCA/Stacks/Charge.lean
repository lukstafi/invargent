import JCA.Stacks.Ledger
import JCA.Stacks.Capacity

namespace JCA.Stacks
open Orient

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A)) (initial : Config Q A)
  {n k : Nat} {x y : Counter.Config (Control c M)}

theorem ledger_entry (i : Fin M.length) (h : (entry c M i).Step x y)
    (before : Ledger c M initial n k x) : Ledger c M initial (n+1) (k+1) y := by
  obtain ⟨a,b,t,u,v,w,rfl,rfl,ga,gb,gt⟩ := recover h
  rw [ledger_main] at before
  rw [ledger_inside]
  obtain rfl : u = a := (M.get i).op.guard_eq ga
  obtain rfl : v = b := gb
  obtain ⟨rfl,rfl⟩ : t = 0 ∧ w = 0 := gt
  obtain ⟨_,xs,ys,r,rfl,rfl⟩ := before
  exact ⟨n,k,xs,ys,rfl,r,rfl,ga,rfl,Nat.zero_le _,by omega⟩

theorem ledger_leave (i : Fin M.length) (h : (leave c M i).Step x y)
    (before : Ledger c M initial n k x) : Ledger c M initial n (k+1) y := by
  obtain ⟨a,b,t,u,v,w,rfl,rfl,ga,gb,gt⟩ := recover h
  rw [ledger_inside] at before
  rw [ledger_main]
  obtain rfl : u = a := ga
  obtain rfl : v = b := gb
  obtain ⟨rfl,rfl⟩ : t = 0 ∧ w = 0 := gt
  obtain ⟨m,l,xs,ys,rfl,r,other,test,pending,_,paid⟩ := before
  obtain ⟨zs,act,out⟩ := (M.get i).op.read c test pending
  have eq : k+1 = l + (M.get i).op.cost c (c.pack xs) (c.pack zs) := by
    rw [out]
    have h := (M.get i).op.cost_eq c (c.pack xs) u
    omega
  rw [eq]
  exact ⟨rfl,zs,ys,r.next (List.get_mem M i) act,out,other⟩

theorem ledger_local (i : Fin M.length) (r : Counter.Edge (Block.Phase c.base))
    (mem : r ∈ (M.get i).op.rules c) (h : (localEdge c M i r).Step x y)
    (before : Ledger c M initial n k x) : Ledger c M initial n (k+1) y := by
  obtain ⟨a,b,t,u,v,w,rfl,rfl,ga,gb,gt⟩ := recover h
  rw [ledger_inside] at before
  rw [ledger_inside]
  have step : Counter.Step ((M.get i).op.rules c) ⟨r.src,a,b,t⟩ ⟨r.tgt,u,v,w⟩ :=
    ⟨r,mem,rfl,rfl,ga,gb,gt⟩
  obtain ⟨other,eq⟩ := (M.get i).op.preserved c step
  obtain ⟨m,l,xs,ys,rfl,path,passive,test,pending,bound,paid⟩ := before
  refine ⟨m,l,xs,ys,rfl,path,passive.trans other,test,pending.trans eq,
    (M.get i).op.capacity c step bound,?_⟩
  have h := (M.get i).op.tick c step
  dsimp only at h
  omega

theorem ledger_step (h : Counter.Step (compile c M) x y)
    (before : Ledger c M initial n k x) :
    Ledger c M initial (n + countEntry c M x) (k+1) y := by
  obtain ⟨e,mem,p⟩ := h
  obtain ⟨i,rfl | rfl | ⟨r,m,rfl⟩⟩ := (generated c M e).mp mem
  · have eq : countEntry c M x = 1 := by
      unfold countEntry
      rw [p.1]
      rfl
    rw [eq]
    exact ledger_entry c M initial i p before
  · have eq : countEntry c M x = 0 := by
      unfold countEntry
      rw [p.1]
      rfl
    rw [eq]
    exact ledger_leave c M initial i p before
  · have eq : countEntry c M x = 0 := by
      unfold countEntry
      rw [p.1]
      rfl
    rw [eq]
    exact ledger_local c M initial i r m p before

end JCA.Stacks
