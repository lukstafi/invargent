import JCA.Programs.Slots

namespace JCA.Programs.Fixed
open Binary Binary.Problem

variable {X : Type} [DecidableEq X]

/-- Keep the last mention of each variable in a finite cover. -/
def dedup : List X → List X
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

@[simp] theorem dedup_mem (xs : List X) (y : X) : y ∈ dedup xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    rw [dedup]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun o => o.elim (fun e => e.symm ▸ h) id⟩
    · simp [ih]

theorem dedup_unique (xs : List X) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [dedup]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨by simpa using h,ih⟩

def enumerate (xs : Cover X) : Roster X :=
  ⟨dedup xs.items,fun x => (dedup_mem _ _).mpr (xs.complete x),dedup_unique _⟩

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

def serial (s : R.Slot) := (s.owner,s.edge.mode,s.edge.side,s.patch)

theorem serial_inj {s t : R.Slot} (e : serial s = serial t) : s = t := by
  rcases s with ⟨i,u,a⟩
  rcases t with ⟨j,v,b⟩
  simp only [serial,Prod.mk.injEq] at e
  obtain ⟨rfl,mode,side,rfl⟩ := e
  rw [Use.mode_side mode side]

def sameSlot [DecidableEq I] : DecidableEq R.Slot := fun s t =>
  if h : serial s = serial t then isTrue (serial_inj h) else isFalse (fun e => h (e ▸ rfl))

def variables [DecidableEq I] [DecidableEq H] (E : R.Index) : Roster R.Var :=
  letI : DecidableEq R.Slot := sameSlot
  enumerate E.variables

end JCA.Programs.Fixed
