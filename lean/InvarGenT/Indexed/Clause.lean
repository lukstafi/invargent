import InvarGenT.Indexed.Guard

namespace InvarGenT.Indexed
open Symbolic SortModel

def clause {k : Nat} (labels : List Nat) (c : Bool) (G : Globals) (Γ : Locals)
    (a : Arm) (gs : Fin k → Guard) (negative : Bool) (s t : TypeExpr)
    (body : Locals → F) : F :=
  match a.openAt s with
  | none => if negative then .top else impossible
  | some o =>
    if clear o.names Γ (.arr s t) then
      let Γ' := o.locals ++ Γ
      .all o.names (require (o.premise ++ facts labels c s o.locals)
        (guarded G Γ' gs (body Γ')))
    else impossible

theorem clause_ok {k : Nat} {labels : List Nat} {c recv : Bool} {G : Globals} {Γ : Locals}
    {a : Arm} {gs : Fin k → Guard} {negative : Bool} {s t : TypeExpr}
    {body : Locals → F} {e : Expr} {ρ : Val}
    (ok : valid ρ (clause labels recv G Γ a gs negative s t body))
    (neg : negative → e = .reject)
    (go : ∀ Γ' τ, valid τ (body Γ') →
      Typed (invariant labels) c (env G τ Γ') e (t.eval τ)) :
    Clause (invariant labels) recv c (env G ρ Γ) a.erase (fun i => (gs i).left.erase)
      (fun i => (gs i).right.erase) e (s.eval ρ) (t.eval ρ) := by
  unfold clause at ok
  split at ok
  · rename_i none
    split at ok
    · rename_i yes
      exact .arm (.inl (neg yes)) (fun Δ bind _ => (a.impossible_arm none ρ Δ bind).elim)
    · exact (absurdity _ ok).elim
  · rename_i o opening
    split at ok
    · rename_i fresh
      refine .arm (.inr (Arm.fits opening ρ)) ?_
      intro Δ match' inv
      have sep : apart o.names s.reads := by
        apply List.all_eq_true.mpr
        exact fun _ m => List.all_eq_true.mp fresh _
          (List.mem_append_right _ (List.mem_append_left _ m))
      obtain ⟨τ,pre,fields⟩ := Arm.bindings opening sep ρ Δ match'
      obtain ⟨same,arr⟩ := independent fresh G ρ τ
      obtain ⟨left,right⟩ := Ty.arr.inj arr
      let σ := update o.names ρ τ
      have next : env G σ (o.locals ++ Γ) = (env G ρ Γ).extend Δ := by
        unfold σ
        rw [extend_ground,same,fields]
      have facts' : allHold σ (facts labels recv s o.locals) := by
        rw [facts_iff]
        unfold σ
        rwa [left,fields]
      have test := (require_iff _ _ σ).mp (ok τ) ((all_append ..).mpr ⟨pre,facts'⟩)
      rw [← next,← right]
      exact guarded_ok test (go _ σ)
    · exact (absurdity _ ok).elim

end InvarGenT.Indexed
