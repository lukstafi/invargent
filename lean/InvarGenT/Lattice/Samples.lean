import InvarGenT.Lattice.Substitute

namespace InvarGenT.Lattice
open Symbolic
variable {p : Order}

namespace Point

def check (v : Point p) (es : List (Edge p)) : Bool :=
  es.all fun e => !v.val e.left || v.val e.right

theorem check_iff (v : Point p) (es : List (Edge p)) :
    v.check es ↔ v.satisfies es := by
  rw [check,List.all_eq_true]
  refine forall_congr' fun e => forall_congr' fun _ => ?_
  change _ ↔ (v.val e.left → v.val e.right)
  cases v.val e.left <;> cases v.val e.right <;> decide

def names (es : List (Edge p)) :=
  es.flatMap fun e => e.left.reads ++ e.right.reads

def Same (xs : List Name) (u v : Point p) := u.w = v.w ∧ ∀ x ∈ xs, u.env x = v.env x

variable {xs : List Name} {u v : Point p}

theorem Same.sub (eq : Same xs u v) {ys : List Name} (incl : ∀ y ∈ ys, y ∈ xs) :
    Same ys u v := ⟨eq.1,fun _ m => eq.2 _ (incl _ m)⟩

theorem Same.put (eq : Same xs u v) (x : Name) (b : Bool) :
    Same xs (u.put x b) (v.put x b) := by
  refine ⟨eq.1,fun y m => ?_⟩
  simp [Point.put,eq.2 _ m]

theorem Same.up (eq : Same xs u v) : Above xs v u :=
  ⟨fun _ h => by rwa [eq.1],fun _ m h => by rwa [eq.2 _ m]⟩

theorem Same.symm (eq : Same xs u v) : Same xs v u := ⟨eq.1.symm,fun x m => (eq.2 x m).symm⟩

theorem Same.agree (eq : Same xs u v) (t : Tree p) (scope : t.InScope xs) :
    u.val t = v.val t :=
  Bool.eq_iff_iff.mpr ⟨Point.up eq.symm.up scope,Point.up eq.up scope⟩

theorem Same.check {es : List (Edge p)} (eq : Same (names es) u v) :
    u.check es = v.check es := by
  unfold Point.check
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  refine forall_congr' fun e => forall_congr' fun m => ?_
  rw [eq.agree e.left (fun _ h => List.mem_flatMap.mpr
      ⟨_,m,List.mem_append_left _ h⟩),
    eq.agree e.right (fun _ h => List.mem_flatMap.mpr
      ⟨_,m,List.mem_append_right _ h⟩)]

def samples (p : Order) (xs : List Name) :=
  p.worlds.flatMap fun w => ((engine p).choices xs).map fun ρ => (⟨w,ρ⟩ : Point p)

theorem sample (v : Point p) (xs : List Name) :
    ∃ u ∈ samples p xs, Same xs v u := by
  obtain ⟨τ,m,h⟩ := (engine p).realize xs v.env
  exact ⟨⟨v.w,τ⟩,List.mem_flatMap.mpr ⟨_,p.covers v.w,List.mem_map.mpr ⟨_,m,rfl⟩⟩,rfl,h⟩

end Point

namespace Search
variable (es gs : List (Edge p)) (x : Name) (scope : List Name)

def forced (u : Point p) := u.check es && !(u.put x false).check gs

/-- Sample each input once. The goal check overwrites x, but the premise
    and the scope may still need its original value. -/
def coordinates :=
  (scope ++ Point.names es ++ (Point.names gs).filter (· != x)).foldr List.insert []

private theorem distinct_inputs (xs : List Name) :
    (xs.foldr List.insert []).Nodup ∧ ∀ y ∈ xs, y ∈ xs.foldr List.insert [] := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldr_cons,List.insert_eq,List.forall_mem_cons]
    split
    · rename_i hit
      exact ⟨ih.1,hit,ih.2⟩
    · rename_i fresh
      exact ⟨List.nodup_cons.mpr ⟨fresh,ih.1⟩,.head _,fun _ m => .tail _ (ih.2 _ m)⟩

theorem coordinates_nodup : (coordinates es gs x scope).Nodup :=
  (distinct_inputs _).1

def positives :=
  (Point.samples p (coordinates es gs x scope)).filter (forced es gs x)

theorem forced_iff (u : Point p) :
    forced es gs x u ↔ u.satisfies es ∧ ¬(u.put x false).satisfies gs := by
  rw [forced,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    Point.check_iff,Point.check_iff]

theorem representative (v : Point p) (h : forced es gs x v) :
    ∃ u ∈ positives es gs x scope, Point.Above scope u v := by
  obtain ⟨u,m,same⟩ := v.sample (coordinates es gs x scope)
  have all := (distinct_inputs (scope ++ Point.names es ++
    (Point.names gs).filter (· != x))).2
  have eq : Point.Same (scope ++ Point.names es) v u :=
    same.sub (fun _ h => all _ (List.mem_append_left _ h))
  refine ⟨u,List.mem_filter.mpr ⟨m,?_⟩,(eq.sub (fun _ m => List.mem_append_left _ m)).up⟩
  have left : Point.Same (Point.names es) v u :=
    eq.sub (fun _ h => List.mem_append_right _ h)
  have right : Point.Same (Point.names gs) (v.put x false) (u.put x false) := by
    refine ⟨same.1,fun y hy => ?_⟩
    by_cases hit : y = x
    · simp [Point.put,hit]
    · have mem := all y (List.mem_append_right _ (List.mem_filter.mpr ⟨hy,by simp [hit]⟩))
      simp only [Point.put,if_neg hit,same.2 y mem]
  rwa [forced,← left.check,← right.check]

end Search
end InvarGenT.Lattice
