import JCA.Designated.RewriteDAG

namespace JCA.Designated.DAG
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
  {L : Nat} {E D C : System rank n} {ps : List (Pivot rank (Fin n))}

theorem path (t : Term rank n) (x : Fin n) (occ : occurs x t)
    (d : (t.eval η).depth ≤ L) :
    ∃ M : List (Term rank n), M.length ≤ L ∧
      ∀ f, Preserves M f → occurs x (f t) := by
  induction t generalizing L with
  | hole i => exact ⟨[],Nat.zero_le _,fun f h => by rw [h.hole]; exact occ⟩
  | node g args ih =>
    obtain ⟨i,o⟩ := occ
    have lt := Nat.lt_of_lt_of_le
      (Tree.shallower (g := g) (fun j => (args j).eval η) i) d
    obtain ⟨M,b,h⟩ := ih i o (Nat.le_refl _)
    refine ⟨node g args :: M,Nat.lt_of_le_of_lt b lt,?_⟩
    intro f keep
    rw [keep.node (.head _)]
    exact ⟨i,h f (keep.smaller (fun _ m => .tail _ m))⟩

theorem paths (ts : List (Term rank n × Fin n))
    (depth : ∀ a ∈ ts, (a.1.eval η).depth ≤ L) :
    ∃ M : List (Term rank n), M.length ≤ ts.length * L ∧
      ∀ f, Preserves M f → ∀ a ∈ ts, occurs a.2 a.1 → occurs a.2 (f a.1) := by
  induction ts with
  | nil => exact ⟨[],Nat.zero_le _,fun _ _ _ m => by cases m⟩
  | cons a ts ih =>
    obtain ⟨M,b,h⟩ := ih (fun _ m => depth _ (.tail _ m))
    rw [List.length_cons,Nat.succ_mul]
    by_cases yes : occurs a.2 a.1
    · obtain ⟨N,c,g⟩ := path _ _ yes (depth _ (.head _))
      refine ⟨M ++ N,by rw [List.length_append]; exact Nat.add_le_add b c,?_⟩
      intro f p u m
      rcases List.mem_cons.mp m with rfl | mem
      · exact fun _ => g f (p.smaller fun _ l => List.mem_append_right _ l)
      · exact h f (p.smaller fun _ l => List.mem_append_left _ l) _ mem
    · refine ⟨M,Nat.le_add_right_of_le b,?_⟩
      intro f p u m o
      rcases List.mem_cons.mp m with rfl | mem
      · exact (yes o).elim
      · exact h f p _ mem o

theorem supports (h : Holds E η) (short : Shallow E η L) :
    ∃ M : List (Term rank n), M.length ≤ (E.length+E.length)*n*L ∧
      ∀ f, Preserves M f → Full E f := by
  have left (t : Term rank n) (m : t ∈ sides E) : (t.eval η).depth ≤ L := by
    rcases List.mem_append.mp m with l | r
    · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp l
      exact short _ mem
    · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp r
      rw [← h e mem]
      exact short _ mem
  obtain ⟨M,b,keep⟩ := paths (pairs (sides E)) (fun _ m => left _ (pairs_iff.mp m))
  rw [pairs_length,sides,List.length_append,List.length_map,List.length_map] at b
  exact ⟨M,b,fun f p t m i => keep f p (t,i) (pairs_iff.mpr m)⟩

theorem preserved {W : Written D C} {f : Term rank n → Term rank n}
    (p : Preserves W.nodes f) {t} (m : t ∈ W.nodes) : f t = t := by
  induction t with
  | hole => exact p.hole _
  | node g args ih =>
    rw [p.node m]
    exact congrArg _ (funext fun i => ih i (W.closed m i))

def siteBound (n m L : Nat) := n * (2*L) + (n+n)*n*L + m

theorem inspections (W : Written D C) (le : E.length ≤ n) (run : Run (E ++ D) ps)
    (len : ps.length ≤ n) (active : Holds (E ++ D) η) (short : Shallow (E ++ D) η L) :
    ∃ M h, M.length ≤ siteBound n W.nodes.length L ∧ Pointers (compose ps) h ∧
      ∀ f, Preserves M f → Full E f ∧ (∀ t ∈ W.nodes, f t = t) ∧
        ∀ θ, Satisfies f θ (E ++ D) → Follows f θ h := by
  obtain ⟨M,h,b,ptr,replay⟩ := inspected run active short
  obtain ⟨N,c,keep⟩ := supports (E := E) (fun _ m => active _ (List.mem_append_left _ m))
    (L := L) (fun _ m => short _ (List.mem_append_left _ m))
  refine ⟨M ++ N ++ W.nodes,h,?_,ptr,?_⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_trans b (Nat.mul_le_mul_right _ len))
      (Nat.le_trans c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add le le))))) _
  · intro f p
    have kept := p.smaller (M := M ++ N) (fun _ m => List.mem_append_left _ m)
    exact ⟨keep _ (kept.smaller (fun _ m => List.mem_append_right _ m)),
      fun _ m => preserved (W := W) (p.smaller (fun _ hit => List.mem_append_right _ hit)) m,
      fun θ => replay _ θ (kept.smaller (fun _ m => List.mem_append_left _ m))⟩

end JCA.Designated.DAG
