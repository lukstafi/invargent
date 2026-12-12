import InvarGenT.Symbolic.Fresh
import InvarGenT.Symbolic.Binding

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

structure Finite (L : Language) where
  worlds : List L.World
  cover : ∀ w, w ∈ worlds
  values : ∀ x, List (L.Val x)
  full : ∀ x v, v ∈ values x
  test : L.World → Values L → L.Atom → Bool
  correct : ∀ w ρ a, test w ρ a ↔ L.holds w ρ a

namespace Finite
variable (d : Finite L)

/-- Enumerate just the named coordinates. Future overwrites may hide
    duplicate names without affecting coverage. -/
def choices (d : Finite L) : List Name → List (Values L)
  | [] => [L.base]
  | x :: xs => (d.choices xs).flatMap fun ρ => (d.values x).map (set ρ x)

theorem realize (xs : List Name) (ρ : Values L) :
    ∃ τ ∈ d.choices xs, Agree xs ρ τ := by
  induction xs with
  | nil => exact ⟨_,.head _,by simp [Agree]⟩
  | cons x xs ih =>
    obtain ⟨τ,m,h⟩ := ih
    refine ⟨set τ x (ρ x),List.mem_flatMap.mpr ⟨τ,m,List.mem_map.mpr ⟨_,d.full _ _,rfl⟩⟩,?_⟩
    intro y n
    by_cases eq : y = x
    · subst y; simp
    · rw [set_away _ _ eq]
      exact h y ((List.mem_cons.mp n).resolve_left eq)

/-- Keep the last occurrence of each coordinate before taking the
    Cartesian product. Repeated uses of a variable need one choice. -/
def coordinates : List Name → List Name
  | [] => []
  | x :: xs => if x ∈ xs then coordinates xs else x :: coordinates xs

theorem mem_coordinates (x : Name) (xs : List Name) : x ∈ coordinates xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases m : y ∈ ys
    · rw [coordinates,if_pos m,ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ m) id⟩
    · simp [coordinates,m,ih]

theorem nodup_coordinates (xs : List Name) : (coordinates xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [coordinates]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by rwa [mem_coordinates],ih⟩

def assignments (xs : List Name) := d.choices (coordinates xs)

theorem covers (xs : List Name) (ρ : Values L) :
    ∃ τ ∈ d.assignments xs, Agree xs ρ τ := by
  obtain ⟨τ,m,h⟩ := d.realize (coordinates xs) ρ
  exact ⟨τ,m,fun x hx => h x ((mem_coordinates x xs).mpr hx)⟩

#guard coordinates (List.replicate 32 0) == [0]

theorem write_eq {xs : List Name} {τ σ : Values L} (h : Agree xs τ σ) (ρ : Values L) :
    write xs ρ τ = write xs ρ σ := by
  funext x
  by_cases m : x ∈ xs
  · rw [write_in _ _ m,write_in _ _ m,h x m]
  · simp [m]

theorem universal (xs : List Name) (ρ : Values L) (p : Values L → Prop) :
    (∀ τ ∈ d.assignments xs, p (write xs ρ τ)) ↔ ∀ τ, p (write xs ρ τ) := by
  refine ⟨fun all τ => ?_,fun h τ _ => h τ⟩
  obtain ⟨σ,m,h⟩ := d.covers xs τ
  rw [write_eq h]; exact all σ m

theorem existential (xs : List Name) (ρ : Values L) (p : Values L → Prop) :
    (∃ τ ∈ d.assignments xs, p (write xs ρ τ)) ↔ ∃ τ, p (write xs ρ τ) := by
  constructor
  · rintro ⟨τ,_,h⟩; exact ⟨_,h⟩
  · rintro ⟨τ,h⟩
    obtain ⟨σ,m,e⟩ := d.covers xs τ
    exact ⟨σ,m,write_eq e ρ ▸ h⟩

def run (d : Finite L) (w : L.World) (ρ : Values L) : Form L → Bool
  | .top => true
  | .atom a => d.test w ρ a
  | .and p q => d.run w ρ p && d.run w ρ q
  | .imp ps q => !ps.all (d.test w ρ) || d.run w ρ q
  | .all xs p => (d.assignments xs).all fun τ => d.run w (write xs ρ τ) p
  | .ex xs p => (d.assignments xs).any fun τ => d.run w (write xs ρ τ) p
  | .satEx xs p =>
    d.worlds.any fun v => (d.assignments xs).any fun τ => d.run v (write xs ρ τ) p

theorem run_iff (w : L.World) (ρ : Values L) (p : Form L) :
    d.run w ρ p ↔ Holds w ρ p := by
  induction p generalizing w ρ with
  | top => simp [run]
  | atom a => exact d.correct w ρ a
  | and p q ih jh => simp [run,ih,jh]
  | imp ps q ih =>
    have pre : ps.all (d.test w ρ) ↔ atoms w ρ ps := by simp [atoms,d.correct]
    rw [run,holds_imp,← pre,← ih]
    cases ps.all (d.test w ρ) <;> simp
  | all xs p ih =>
    simp only [run,List.all_eq_true,ih,holds_all]
    exact d.universal xs ρ (fun τ => Holds w τ p)
  | ex xs p ih =>
    simp only [run,List.any_eq_true,ih,holds_ex]
    exact d.existential xs ρ (fun τ => Holds w τ p)
  | satEx xs p ih =>
    simp only [run,List.any_eq_true,ih,holds_satEx,d.cover,true_and]
    exact exists_congr fun v => d.existential xs ρ (fun τ => Holds v τ p)

end Finite
end InvarGenT.Symbolic
