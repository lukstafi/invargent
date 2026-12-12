import JCA.Designated.Escape

namespace JCA.Designated
open Pattern

variable {S X B : Type} {rank : S → Nat} {n : Nat}

theorem solved_sublist {F E : Constraint rank X} (sub : F.Sublist E) (h : Solved E) :
    Solved F := by
  refine ⟨(sub.map _).nodup h.1,?_⟩
  intro e m
  obtain ⟨a,b⟩ := h.2 e (sub.subset m)
  exact ⟨a,fun x hx hit => b x hx ((sub.map _).subset hit)⟩

variable {U T K : Mask n} {order : Comparison n} {mode : Rule}
    {E F : Matrix rank n B}

theorem escape_sublist (sub : F.Sublist E) (h : Escape U K order mode E) :
    Escape U K order mode F := by
  have w : Weak U K order E → Weak U K order F := fun a e m => a e (sub.subset m)
  have s : Strong U K order E → Strong U K order F :=
    fun a => ⟨solved_sublist sub a.1,fun e m => a.2 e (sub.subset m)⟩
  cases mode with
  | weak => exact w h
  | strong => exact s h
  | both => exact ⟨w h.1,s h.2⟩

theorem leading_sublist [DecidablePred T] {R : Read n B} (sub : F.Sublist E)
    (h : Leading U T R E) : Leading U T R F := by
  obtain ⟨w,p,ok⟩ := h
  refine ⟨w,p,fun b => ?_⟩
  obtain ⟨play,l,v⟩ := ok b
  exact ⟨play,l,fun t e m => v t e ((sub.map _).subset m)⟩

private theorem unique {Y : Type} (f : X → Y) {xs : List X} (h : (xs.map f).Nodup)
    {x y} (mx : x ∈ xs) (my : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp mx with rfl | mx'
    · rcases List.mem_cons.mp my with rfl | my
      · rfl
      · exact (no (List.mem_map.mpr ⟨y,my,eq.symm⟩)).elim
    · rcases List.mem_cons.mp my with rfl | my
      · exact (no (List.mem_map.mpr ⟨x,mx',eq⟩)).elim
      · exact ih tail mx' my

theorem solved_assign {D : Constraint rank X} (ok : Solved D) (t : X → Tree rank) :
    ∃ s, Holds D s ∧ ∀ x, some x ∉ D.map head? → s x = t x := by
  classical
  let defines := fun x => ∃ e ∈ D, head? e = some x
  let s := fun x => if p : defines x then p.choose.rhs.eval t else t x
  have keep (x) (h : some x ∉ D.map head?) : s x = t x :=
    dif_neg (fun p => h (List.mem_map.mpr p))
  refine ⟨s,?_,keep⟩
  intro e m
  obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp (ok.2 e m).1
  have lhs : e.lhs = hole x := by
    rw [head?] at h
    cases eq : e.lhs <;> simp_all only [reduceCtorEq,Option.some.injEq]
  have p : defines x := ⟨e,m,h⟩
  have eq : p.choose = e := unique _ ok.1 p.choose_spec.1 m (p.choose_spec.2.trans h.symm)
  have rhs : e.rhs.eval s = e.rhs.eval t :=
    congr_eval _ fun y o => keep y ((ok.2 e m).2 _ ((mem_vars ..).mpr o))
  rw [rhs,lhs,eval]
  simp only [s,dif_pos p,eq]

def publicHead (e : Eqn rank (Var n B)) : Bool :=
  match e.lhs with
  | hole (.inl _) => true
  | _ => false

theorem publicHead_iff (e : Eqn rank (Var n B)) :
    publicHead e ↔ ∃ i, e.lhs = hole (.inl i) := by
  cases e with
  | mk l r =>
    cases l with
    | hole x => cases x <;> simp [publicHead]
    | node => simp [publicHead]

/-- An omitted private head never occurs on a right side. Given a
    satisfying assignment on the remaining equations, evaluate those
    right sides once to extend it. -/
theorem delete_private (ok : Solved E) :
    projects (E.filter publicHead) = projects E := by
  classical
  funext g
  apply propext
  constructor
  · rintro ⟨b,h⟩
    let val := Sum.elim g b
    let defines := fun x => ∃ e ∈ E, e.lhs = hole (.inr x)
    let β := fun x => if p : defines x then p.choose.rhs.eval val else b x
    refine ⟨β,?_⟩
    intro e m
    have rhs : e.rhs.eval (Sum.elim g β) = e.rhs.eval val := by
      apply congr_eval
      rintro (i|x) occ
      · rfl
      · have no : ¬ defines x := by
          rintro ⟨f,mf,eq⟩
          exact (ok.2 e m).2 _ ((mem_vars ..).mpr occ)
            (List.mem_map.mpr ⟨f,mf,by rw [head?,eq]⟩)
        exact dif_neg no
    rw [rhs]
    cases eq : e.lhs with
    | node =>
      have impossible := (ok.2 e m).1
      rw [head?,eq] at impossible
      contradiction
    | hole x =>
      cases x with
      | inl i =>
        have found := h e (List.mem_filter.mpr ⟨m,(publicHead_iff _).mpr ⟨i,eq⟩⟩)
        rw [eq] at found
        exact found
      | inr x =>
        have p : defines x := ⟨e,m,eq⟩
        have same : p.choose = e := unique _ ok.1 p.choose_spec.1 m
          (by rw [head?,head?,p.choose_spec.2,eq])
        simp only [eval,Sum.elim_inr,β,dif_pos p,same]
  · exact fun ⟨b,h⟩ => ⟨b,fun e m => h e (List.mem_filter.mp m).1⟩

end JCA.Designated
