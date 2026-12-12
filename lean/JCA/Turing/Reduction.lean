import JCA.Turing.Paths
import JCA.Turing.Window

namespace JCA.Turing
open Stacks

variable {Q A : Type} (M : Machine Q A) (qs : Binary.Cover Q) (alphabet : Binary.Cover A)

/-- The first count is the number of machine instructions. The second
    is the sum of their stack costs plus the final drain. -/
inductive Count : Window Q A → Nat → Nat → Prop
  | halt {x} : Window.read M x = none → Count x 0 (cleanup x)
  | step {x q a d n k} : Window.read M x = some (q,a,d) →
      Count (x.move M.blank q a d) n k → Count x (n+1) (d.cost + k)

theorem counted {x : Window Q A} :
    Window.Finishes M x ↔ ∃ n k, Count M x n k := by
  constructor
  · intro h
    induction h with
    | halt no => exact ⟨_,_,.halt no⟩
    | step yes _ ih =>
      obtain ⟨n,k,h⟩ := ih
      exact ⟨_,_,.step yes h⟩
  · rintro ⟨n,k,h⟩
    induction h with
    | halt no => exact .halt no
    | step yes _ ih => exact .step yes ih

theorem count_path {x : Window Q A} {n k} (h : Count M x n k) :
    Path (Step (compile M qs alphabet)) k (pack x) goal := by
  induction h with
  | halt no => exact halt _ _ _ no
  | step yes _ ih => exact (execute _ _ _ yes).trans ih

theorem terminal (y : Config (State Q A) A) : ¬ Step (compile M qs alphabet) goal y := by
  intro h
  cases (step_iff _ _ _ _ _).mp h

/-- A path to the terminal state must traverse every edge of any
    prescribed path out of its start. It cannot stop inside a move. -/
theorem suffix {x y : Config (State Q A) A} {n k}
    (p : Path (Step (compile M qs alphabet)) n x y)
    (r : Path (Step (compile M qs alphabet)) k x goal) :
    ∃ m, k = n + m ∧ Path (Step (compile M qs alphabet)) m y goal := by
  induction p generalizing k with
  | refl => exact ⟨k,(Nat.zero_add _).symm,r⟩
  | cons h _ ih =>
    cases r with
    | refl => exact (terminal _ _ _ _ h).elim
    | cons first rest =>
      obtain rfl := deterministic _ _ _ h first
      obtain ⟨m,e,t⟩ := ih rest
      exact ⟨m,by omega,t⟩

theorem path_count {x : Window Q A} {k}
    (r : Path (Step (compile M qs alphabet)) k (pack x) goal) :
    ∃ n, Count M x n k := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    cases e : Window.read M x with
    | none =>
      obtain ⟨m,eq,t⟩ := suffix _ _ _ (halt _ _ _ e) r
      cases t with
      | refl => exact eq.symm ▸ ⟨_,.halt e⟩
      | cons first _ => exact (terminal _ _ _ _ first).elim
    | some action =>
      obtain ⟨q,a,d⟩ := action
      obtain ⟨m,eq,t⟩ := suffix _ _ _ (execute _ _ _ e) r
      have := d.cost_range
      obtain ⟨n,z⟩ := ih m (by omega) t
      rw [eq]
      exact ⟨_,.step e z⟩

theorem reduction (w : List A) :
    Stacks.Run (compile M qs alphabet) (start M w) goal ↔ M.Halts w := by
  rw [← Window.input_iff, counted]
  constructor
  · intro r
    obtain ⟨k,p⟩ := r.count
    obtain ⟨n,c⟩ := path_count M qs alphabet (x := Window.initial M w) p
    exact ⟨n,k,c⟩
  · rintro ⟨n,k,c⟩
    exact (count_path M qs alphabet c).stack_run

end JCA.Turing
