import JCA.LocalSlots.Inhabited

namespace JCA.LocalSlots.Singleton
open Programs Pattern

def symbols : Roster Unit := ⟨[()],by simp,by simp⟩

def rank : Unit → Nat := fun _ => 0
def a : Tree rank := .node () Fin.elim0

/-- Each constructor forgets its only field index, while the body
    demands a. Over the old signature that demand is vacuous. -/
def P : Program rank Unit where
  xs := symbols
  β _ := Unit
  γ _ := Unit
  beta _ := symbols
  gamma _ := symbols
  K _ _ := lift a
  U _ _ := lift a

theorem bounded : Restricted.Bounded P 1 := by
  intro i
  exact ⟨fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩

theorem separate : Restricted.NoCross P := by
  intro i
  exact ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem accepted : Old.Accept P (fun _ => (lift a : Pattern rank Unit)) := by
  have s : ∀ u v : Unit, u = v := fun _ _ => rfl
  intro i
  exact ⟨⟨_,⟨fun _ => a,fun _ => rfl⟩,fun _ => a,fun _ => rfl⟩,
    fun _ _ _ _ => ⟨fun _ => a,fun _ => Old.only_tree s _ _⟩⟩

/-- There are many ground types in the program's actual signature.
    `Old.raw` needs the nontriviality hypothesis for arbitrary K and U. -/
theorem rejected : ¬ HasPrefixAnswer P.univ P.premise P.conclusion := by
  rw [Restricted.Equivalence.raw symbols (fun _ _ => False) (fun _ => True),
    ← Restricted.exists_iff]
  rintro ⟨_,_,h⟩
  obtain ⟨z,e⟩ := clear_of_accept P h false () (fun _ => no_lift a ())
  cases e

end JCA.LocalSlots.Singleton
