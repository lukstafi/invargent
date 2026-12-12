import JCA.Designated.Primitive

namespace JCA.Designated.DAG
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
  {U K : Mask n} {order : Comparison n} {mode : Rule} {L : Nat}

theorem valid_atom (K : Mask n) (order : Comparison n)
    (p q : Term rank n) (v : (originalGame U).Wins [⟨p,q⟩])
    (active : p.eval η = q.eval η) (short : (p.eval η).depth ≤ L) :
    ∃ F : System rank n, (∀ e ∈ F, Primitive U K order e) ∧ Shallow F η L ∧
      ∀ t, Holds F t ↔ p.eval t = q.eval t := by
  have swap (a : Term rank n) (i) (ok : (originalGame U).Wins [⟨a,hole i⟩])
      (eq : a.eval η = η i) (bound : (a.eval η).depth ≤ L) :
      ∃ F : System rank n, (∀ e ∈ F, Primitive U K order e) ∧ Shallow F η L ∧
        ∀ t, Holds F t ↔ a.eval t = (hole i).eval t := by
    obtain ⟨g,l,w⟩ := ok
    refine ⟨[⟨hole i,a⟩],?_,?_,by simp [Holds,eq_comm]⟩
    · intro e m
      cases List.mem_singleton.mp m
      exact .inr ⟨⟨i,rfl⟩,g,l,fun t => by
        simp only [Holds,List.forall_mem_singleton]
        exact (w t _ (.head _)).symm⟩
    · intro e m
      cases List.mem_singleton.mp m
      rw [eq] at bound; exact bound
  induction p generalizing q with
  | hole i =>
    refine ⟨[⟨hole i,q⟩],?_,?_,by simp [Holds]⟩
    · intro e m
      cases List.mem_singleton.mp m
      exact .inr ⟨⟨i,rfl⟩,v⟩
    · intro e m
      cases List.mem_singleton.mp m
      exact short
  | node g args ih =>
    cases q with
    | hole i => exact swap _ _ v (by assumption) short
    | node f xs =>
      obtain ⟨play,l,w⟩ := v
      cases (Tree.node.inj (w η _ (.head _))).1
      have same (t) (i) : (args i).eval (play t) = (xs i).eval (play t) :=
        congrFun (eq_of_heq (Tree.node.inj (w t _ (.head _))).2) i
      have child (i) := ih i (xs i) ⟨play,l,fun t => by simpa [Holds] using same t i⟩
        (congrFun (eq_of_heq (Tree.node.inj active).2) i)
        (Nat.le_trans (Nat.le_of_lt (Tree.shallower (g := g)
          (fun j => (args j).eval η) i)) short)
      refine ⟨(names _).flatMap fun i => (child i).choose,?_,?_,?_⟩
      · intro e m
        obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp m
        exact (child i).choose_spec.1 _ mem
      · intro e m
        obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp m
        exact (child i).choose_spec.2.1 _ mem
      · intro t
        constructor
        · intro h
          rw [eval,eval]
          exact congrArg _ (funext fun i => ((child i).choose_spec.2.2 t).mp
            (fun e m => h e (List.mem_flatMap.mpr ⟨_,mem_names i,m⟩)))
        · intro eq e m
          obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp m
          exact ((child i).choose_spec.2.2 t).mpr
            (congrFun (eq_of_heq (Tree.node.inj eq).2) i) e mem

variable {E : System rank n}

theorem reduce_weak (h : Weak U K order (embed E)) (active : Holds E η) (s : Shallow E η L) :
    ∃ F : System rank n, (∀ e ∈ F, Primitive U K order e) ∧ Shallow F η L ∧
      ∀ t, Holds F t ↔ Holds E t := by
  induction E with
  | nil => exact ⟨[],by simp,(fun _ m => by cases m),fun _ => Iff.rfl⟩
  | cons a E ih =>
    obtain ⟨F,nf,sf,ef⟩ := ih (fun _ m => h _ (.tail _ m))
      (fun _ m => active _ (.tail _ m)) (fun _ m => s _ (.tail _ m))
    rcases h (embedEq a) (.head _) with scope | valid
    · refine ⟨a :: F,?_,?_,?_⟩
      · intro e m
        rcases List.mem_cons.mp m with rfl | hit
        · exact .inl scope
        · exact nf _ hit
      · intro e m
        rcases List.mem_cons.mp m with rfl | hit
        · exact s _ (.head _)
        · exact sf _ hit
      · intro t
        have eq := ef t
        simp only [Holds,List.forall_mem_cons] at *
        rw [eq]
    · obtain ⟨G,ng,sg,eg⟩ := valid_atom K order a.lhs a.rhs ((original_iff U [a]).mp valid)
        (active _ (.head _)) (s _ (.head _))
      refine ⟨G ++ F,fun e m => (List.mem_append.mp m).elim (ng e) (nf e),
        fun e m => (List.mem_append.mp m).elim (sg e) (sf e),?_⟩
      intro t
      have eq := ef t
      have atom := eg t
      simp only [Holds,List.forall_mem_append,List.forall_mem_cons] at *
      rw [atom,eq]

theorem weak_of_normal (h : ∀ e ∈ E, Primitive U K order e) : Weak U K order (embed E) := by
  intro a hit
  obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
  exact (h e m).imp id (fun v => (original_iff U [e]).mpr v.2)

theorem solved_lhs (h : Solved (embed E)) (e) (m : e ∈ E) : ∃ x, e.lhs = hole x := by
  have yes := (h.2 (embedEq e) (List.mem_map.mpr ⟨_,m,rfl⟩)).1
  obtain ⟨i|x,eq⟩ := Option.isSome_iff_exists.mp yes
  · exact ⟨i,(embed_hole ..).mp ((head_iff ..).mp eq)⟩
  · cases x

/-- Retain all scoped atoms as written. Split an atom only when it
    actually needs the individual-validity exemption. -/
theorem normalize (esc : Escape U K order mode (embed E))
    (size : E.length ≤ n) (active : Holds E η) (s : Shallow E η L) :
    ∃ F : System rank n, F.length ≤ n ∧ Normal U K order mode F ∧
      Escape U K order mode (embed F) ∧ Shallow F η L ∧ ∀ t, Holds F t ↔ Holds E t := by
  cases mode with
  | strong => exact ⟨E,size,fun h => (h rfl).elim,esc,s,fun _ => Iff.rfl⟩
  | both =>
    refine ⟨E,size,?_,esc,s,fun _ => Iff.rfl⟩
    intro _ e m
    exact (esc.1 _ (List.mem_map.mpr ⟨e,m,rfl⟩)).imp id
      (fun v => ⟨solved_lhs esc.2.1 e m,(original_iff U [e]).mp v⟩)
  | weak =>
    obtain ⟨F,h,short,eq⟩ := reduce_weak esc active s
    obtain ⟨_,run,len⟩ := guided_fin ((eq _).mpr active)
    obtain ⟨G,sub,le,r⟩ := core_run run
    have g : ∀ e ∈ G, Primitive U K order e := fun _ m => h _ (sub.subset m)
    exact ⟨G,Nat.le_trans le len,fun _ => g,weak_of_normal g,fun _ m => short _ (sub.subset m),
      fun t => ⟨fun hit => (eq t).mp (r t hit),fun ok e m => (eq t).mpr ok e (sub.subset m)⟩⟩

end JCA.Designated.DAG
