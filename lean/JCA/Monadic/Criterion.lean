import JCA.Monadic.Transport

namespace JCA.Monadic
variable {A C H : Type} [DecidableEq C] [DecidableEq H]
  {θ : H → Ground A C} {d c : Rows A C H}

def finish (θ : H → Ground A C) (l : Leaf C H) := (read θ l).2

omit [DecidableEq C] [DecidableEq H] in
theorem finish_same (ok : holds d θ) : ConstantOn (edges d) (finish θ) := by
  rw [ConstantOn,edges,List.forall_mem_map]
  intro p m
  have eq := congrArg Prod.snd (ok p m)
  exact eq

def Rooted (d : Rows A C H) (l : Leaf C H) :=
  ∃ z, classes (edges d) l = classes (edges d) (.inl z)

theorem rooted_end (ok : holds d θ) {l} (fixed : Rooted d l) :
    classes (edges d) l = classes (edges d) (.inl (finish θ l)) := by
  obtain ⟨z,eq⟩ := fixed
  have id : finish θ l = z := sameClass (finish_same ok) eq
  rwa [id]

/-- Replace the final constant throughout one component containing no
    named constant. Every prefix in a premise equation stays unchanged. -/
def replace (d : Rows A C H) (θ : H → Ground A C) (l : Leaf C H)
    (u : Ground A C) (x : H) :=
  if classes (edges d) (.inr x) = classes (edges d) l then add (θ x).1 u else θ x

theorem replace_value {l} (free : ¬Rooted d l) (u : Ground A C) (t : Term A C H) :
    t.value (replace d θ l u) =
    if classes (edges d) t.leaf = classes (edges d) l then add (t.value θ).1 u
    else t.value θ := by
  obtain ⟨w,z|x⟩ := t
  · have away : classes (edges d) (.inl z) ≠ classes (edges d) l :=
      fun eq => free ⟨z,eq.symm⟩
    simp [Term.value,read,away]
  · simp only [Term.value,read,replace]
    split <;> simp [add]

theorem replace_ok (ok : holds d θ) {l} (free : ¬Rooted d l) (u : Ground A C) :
    holds d (replace d θ l u) := by
  have edges_ok := classes_ok (edges d)
  intro p m
  have e : classes (edges d) p.1.leaf = classes (edges d) p.2.leaf :=
    edges_ok _ (List.mem_map.mpr ⟨p,m,rfl⟩)
  rw [replace_value free,replace_value free,e,ok p m]

variable (base other : Ground A C) (ne : base ≠ other)
include ne

theorem forced (ok : holds d θ) (a b : Term A C H)
    (all : ∀ ρ, holds d ρ → a.value ρ = b.value ρ)
    (free : ¬Rooted d a.leaf) :
    classes (edges d) a.leaf = classes (edges d) b.leaf := by
  apply Classical.byContradiction
  intro diff
  have one (u : Ground A C) : add (a.value θ).1 u = b.value θ := by
    have e := all _ (replace_ok ok free u)
    rwa [replace_value free,replace_value free,if_pos rfl,if_neg (Ne.symm diff)] at e
  exact ne (add_cancel.mp ((one base).trans (one other).symm))

theorem necessary (ok : Valid d c) : Linked d c := by
  obtain ⟨⟨σ,h⟩,all⟩ := ok
  rw [Linked,ConstantOn,edges,List.forall_mem_map]
  intro p m
  by_cases left : Rooted d p.1.leaf
  · by_cases right : Rooted d p.2.leaf
    · have eq := congrArg Prod.snd (all _ h p m)
      have equal : finish σ p.1.leaf = finish σ p.2.leaf := eq
      rw [rooted_end h left,rooted_end h right,equal]
    · exact (forced base other ne h _ _ (fun ρ b => (all ρ b p m).symm) right).symm
  · exact forced base other ne h _ _ (fun ρ b => all ρ b p m) left

/-- A single joint instance of the premise and conclusion suffices if
    every conclusion edge lies within a premise component. -/
theorem criterion [DecidableEq A] :
    Valid d c ↔ Linked d c ∧ ∃ θ, holds d θ ∧ holds c θ := by
  constructor
  · intro valid
    obtain ⟨θ,h⟩ := valid.1
    exact ⟨necessary base other ne valid,θ,h,valid.2 θ h⟩
  · rintro ⟨link,θ,a,b⟩
    exact ⟨⟨θ,a⟩,fun _ h => transport link a h b⟩

end JCA.Monadic
