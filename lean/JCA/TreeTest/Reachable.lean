import JCA.TreeTest.Table
import JCA.DAG.Saturation

/- Project the witness-carrying table onto the finite saturation of states.
   A stationary projection suffices. Witnesses need not stabilize. -/
namespace JCA.TreeTest.Machine
open Chains

variable {C S : Type} (M : Machine C S) [DecidableEq S]

def space : DAG.Space S := ⟨M.states.items,M.states.complete⟩

def fire (old : List S) (s : S) : Bool :=
  M.constants.items.any (fun c => decide (M.leaf c = s)) ||
    old.any (fun l => old.any fun r => decide (M.fork l r = s))

theorem fire_iff (old : List S) (s : S) :
    M.fire old s ↔ (∃ c, M.leaf c = s) ∨
      ∃ l ∈ old, ∃ r ∈ old, M.fork l r = s := by
  simp [fire,M.constants.complete]

theorem known_run (k : Nat) (s : S) :
    Known (M.run k) s ↔ s ∈ M.space.iterate M.fire k := by
  induction k generalizing s with
  | zero => simp [Known,run,DAG.Space.iterate]
  | succ k ih =>
    rw [run,M.known_round,M.known_candidates,DAG.Space.iterate,
      DAG.Space.mem_step,M.fire_iff]
    simp only [ih]

theorem known_table (s : S) : Known M.table s ↔ s ∈ M.space.close M.fire := by
  rw [table_eq,M.known_run,DAG.Space.close_eq]
  rfl

theorem closed (s : S) (h : Known (M.candidates M.table) s) : Known M.table s := by
  rw [M.known_table]
  apply DAG.Space.insert
  rw [M.fire_iff]
  simpa only [M.known_candidates,M.known_table] using h

theorem reached (t : Data C) : Known M.table (M.eval t) := by
  induction t with
  | leaf c =>
    exact M.closed _ ((M.known_candidates ..).mpr (.inl ⟨c,rfl⟩))
  | fork l r hl hr =>
    exact M.closed _ ((M.known_candidates ..).mpr (.inr ⟨_,hl,_,hr,rfl⟩))

/-- The first witness tagged by this state, if any. -/
def representative (s : S) := (pick M.table s).map Prod.snd

theorem representative_mem {s : S} {t : Data C}
    (h : M.representative s = some t) : (s,t) ∈ M.table := by
  obtain ⟨⟨a,u⟩,ha,he⟩ := Option.map_eq_some.mp h
  have eq : a = s := (pick_mem ha).2
  change u = t at he
  rw [← eq,← he]
  exact (pick_mem ha).1

theorem eval_representative {s : S} {t : Data C}
    (h : M.representative s = some t) : M.eval t = s :=
  M.valid_table _ (M.representative_mem h)

theorem represented (t : Data C) : ∃ r, M.representative (M.eval t) = some r := by
  obtain ⟨r,hr⟩ := (pick_iff ..).mp (M.reached t)
  exact ⟨r,by rw [representative,hr]; rfl⟩

theorem representative_iff (s : S) :
    (M.representative s).isSome ↔ ∃ t, M.eval t = s := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,M.eval_representative ht⟩
  · rintro ⟨t,rfl⟩
    exact M.represented t

theorem unreachable {s : S} (h : M.representative s = none) (t : Data C) :
    M.eval t ≠ s := by
  intro he
  have impossible := (M.representative_iff s).mpr ⟨t,he⟩
  rw [h] at impossible
  contradiction

end JCA.TreeTest.Machine
