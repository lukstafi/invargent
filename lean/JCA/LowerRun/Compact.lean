import JCA.LowerRun.Render
import JCA.LowerRun.Normalize

namespace JCA.LowerRun
open Words

variable {S A X : Type} {rank : S → Nat} {n : Nat}

def Faithful (gs : List (Gate A X)) (f : X → Fin n) :=
  ∀ x ∈ Gate.support gs, ∀ y ∈ Gate.support gs, f x = f y → x = y

def rename (f : X → Fin n) (g : Gate A X) := g.rename fun x _ => f x

theorem feasible_iff {gs : List (Gate A X)} {f : X → Fin n} (ok : Faithful gs f) :
    Gate.Feasible (gs.map (rename f)) ↔ Gate.Feasible gs := by
  classical
  simp only [Gate.Feasible,Gate.All,List.forall_mem_map]
  constructor
  · rintro ⟨τ,h⟩
    exact ⟨τ ∘ f,fun g m => (g.rename_iff (fun x _ => f x) (τ := τ) (σ := τ ∘ f) (fun _ _ => rfl)).mp (h g m)⟩
  · rintro ⟨σ,h⟩
    let τ (i : Fin n) :=
      if p : ∃ x ∈ Gate.support gs, f x = i then σ p.choose else []
    refine ⟨τ,fun g m => (g.rename_iff _ ?_).mpr (h g m)⟩
    intro x mem
    have inside : x ∈ Gate.support gs := List.mem_flatMap.mpr ⟨g,m,mem⟩
    have yes : ∃ y ∈ Gate.support gs, f y = f x := ⟨x,inside,rfl⟩
    exact (dif_pos yes).trans (congrArg σ
      (ok _ yes.choose_spec.1 x inside yes.choose_spec.2))

variable (s : Signature rank)

def assemble (n : Nat) (f : X → Fin n) (gs : List (Gate (Letter rank) X)) :=
  materialize s (batch n (gs.map (rename f)))

theorem assemble_iff (mono : ∀ a, rank a ≤ 1)
    {gs : List (Gate (Letter rank) X)} {f : X → Fin n} (ok : Faithful gs f) :
    let p := assemble s n f gs
    HasAnswer p.D p.C ↔ Gate.Feasible gs :=
  (materialize_iff s _).trans (((batch n (gs.map (rename f))).reduction s mono).trans
    (feasible_iff ok))

theorem dimensions (f : X → Fin n) (gs : List (Gate (Letter rank) X)) :
    let p := assemble s n f gs
    p.n = width n ∧ p.rows.size = 2 + 5*n + gs.length :=
  ⟨rfl,by simp [assemble,height,batch]⟩

namespace Meter

/-- At most three applications of the numbering function per gate.
    The companion computation must already include its lookup fee. -/
def gate {f : X → Fin n} {d : Nat} (F : ∀ x, DAG.Run (f x) d) :
    (g : Gate A X) → DAG.Run (rename f g) (3*d+4)
  | .unit x =>
    let a := F x
    ⟨.unit a.result,a.ticks+2,by rw [a.correct]; rfl,by have := a.bound; omega⟩
  | .letter l x y =>
    let a := F x
    let b := F y
    ⟨.letter l a.result b.result,a.ticks+b.ticks+3,
      by rw [a.correct,b.correct]; rfl,by have := a.bound; have := b.bound; omega⟩
  | .product x y z =>
    let a := F x
    let b := F y
    let c := F z
    ⟨.product a.result b.result c.result,a.ticks+b.ticks+c.ticks+4,
      by rw [a.correct,b.correct,c.correct]; rfl,
      by have := a.bound; have := b.bound; have := c.bound; omega⟩
  | .copy x y =>
    let a := F x
    let b := F y
    ⟨.copy a.result b.result,a.ticks+b.ticks+3,
      by rw [a.correct,b.correct]; rfl,by have := a.bound; have := b.bound; omega⟩

def assembleCost (n k d : Nat) := k * (3*d+6) + 1 + tableCost n k

def build {f : X → Fin n} {d : Nat} (F : ∀ x, DAG.Run (f x) d)
    (gs : List (Gate (Letter rank) X)) :
    DAG.Run (assemble s n f gs) (assembleCost n gs.length d) :=
  let r := map (gate F) gs
  let a := render s n r.result
  ⟨a.result,r.ticks+a.ticks,by rw [a.correct,r.correct]; rfl,
    Nat.add_le_add r.bound (Nat.le_trans a.bound
      (by rw [r.correct,List.length_map]; exact Nat.le_refl _))⟩

end Meter
end JCA.LowerRun
