import JCA.Programs.Slots

namespace JCA.Programs.Fixed
open Pattern Branching Binary Binary.Signature Binary.Problem

variable {G I H S : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {r : S → Nat}
    [DecidableEq I] (E : R.Index) (l : I → Source L H)

/-- The K declarations copy every coordinate. Only the slot positions
    carry a proper term. Changing the left goals leaves every K fixed. -/
def K (i : Bool) : R.Var → Term (Coord H I)
  | .inl c => hole c
  | .inr s => embed (E.plan.openValue i (body R) s)

def copy : H ⊕ I → Coord H I
  | .inl x => .inl x
  | .inr j => .inr (j,false)

def start (R : Problem L H) (l : I → Source L H) (i : Bool) (j : I) : Bin (H ⊕ I) :=
  if R.group j = i then cell L j (encode L (fun x => .hole (.inl x)) (l j)) (.hole (.inr j))
  else .hole (.inr j)

/-- The U declarations copy the data and Z. For an active goal j
    they prepend its left side to Zⱼ at Yⱼ. -/
def U (R : Problem L H) (l : I → Source L H) (i : Bool) : Coord H I → Term (H ⊕ I)
  | .inl h => hole (.inl h)
  | .inr (j,false) => hole (.inr j)
  | .inr (j,true) => embed (start R l i j)

noncomputable def program : Program arity R.Var where
  xs := Roster.ofCover E.variables
  β _ := Coord H I
  γ _ := H ⊕ I
  beta _ := Roster.ofCover E.coords
  gamma _ := Roster.ofCover (E.data.sum E.goals)
  K := K E
  U := U R l

theorem guard (F : Frames arity r) (keep : F.Keeps) (i : Bool) (g : R.Var → Tree r) :
    Holds (F.translate (D E l i)) g ↔
      ∃ b, (fun x => (F.term (K E i x)).eval b) = g := by
  rw [D,holds_relabel,unpack_premise _ _ keep]
  have slot (s : (change R l).Slot) :
      (F.term (rhs (index E l).plan i s)).eval (fun x => g (toOld l x)) =
        (F.term (K E i (.inr (backSlot l s)))).eval (fun x => g (.inl x)) := by
    unfold Branching.rhs
    rw [← subst_open,unchanged]
    exact read_sub F _ _ _
  simp only [slot]
  constructor
  · intro h
    refine ⟨fun c => g (.inl c),?_⟩
    funext x
    cases x with
    | inl c => rfl
    | inr s =>
      have e := h (newSlot l s)
      simpa only [toOld,Sum.map_inr,back_new] using e.symm
  · rintro ⟨b,rfl⟩ s
    rfl

omit [DecidableEq I] in
theorem start_eq (i : Bool) (j : I) :
    ((change R l).conclusionEq i j).2 =
      (start R l i j).sub (fun x => .hole (.inl (copy x))) := by
  unfold conclusionEq start
  simp only [change]
  split
  · rw [cell_sub,encode_sub]
    rfl
  · rfl

theorem use (F : Frames arity r) (keep : F.Keeps) (i : Bool) (g : R.Var → Tree r) :
    Holds (F.translate (C E l i)) g ↔
      ∃ c, (fun y => (F.term (U R l i y)).eval c) = fun y => g (.inl y) := by
  rw [C,holds_relabel]
  change Holds (F.translate (Signature.translate
    [bundle (((index E l).equations (index E l).plan i).conclusion)])) _ ↔ _
  rw [F.unpack keep]
  constructor
  · intro h
    refine ⟨fun x => g (.inl (copy x)),?_⟩
    funext y
    rcases y with x | ⟨j,_|_⟩
    · rfl
    · rfl
    · have eq := h _ (List.mem_map.mpr ⟨j,E.goals.complete j,rfl⟩)
      rw [start_eq,read_sub] at eq
      exact eq.symm
  · rintro ⟨c,h⟩ e mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    rw [start_eq,read_sub]
    have same (x : H ⊕ I) : g (.inl (copy x)) = c x := by
      rw [← congrFun h (copy x)]
      cases x <;> rfl
    change g (.inl (.inr (j,true))) = F.read (fun x => g (.inl (copy x))) _
    rw [funext same]
    exact (congrFun h (.inr (j,true))).symm

noncomputable def compiles : Compiles (program E l) (D E l) (C E l) where
  copy _ := copy
  guard := guard E l _ (program E l).keeps
  use i b := use E l _ (program E l).keeps i ((program E l).introIndices i b)
  residual i c y := by
    change _ = c (show H ⊕ I from y)
    rcases y with _|_ <;> rfl

theorem typing (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) (base : Ground L) :
    Core.Inhabits (program E l) Core.binary Γ inv ↔ ∃ d, (change R l).Solves d :=
  (Core.typing _ (compiles E l) Γ inv).trans
    ((compiles E l).binary.trans (reduction E l base))

end JCA.Programs.Fixed
