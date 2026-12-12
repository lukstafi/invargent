import InvarGenT.Indexed.Guarantee

namespace InvarGenT.Indexed.Append
open Runtime Symbolic

/-- No derivation for this program can change its return type. This
    argument does not use the annotations of individual applications. -/
theorem unique {xs ys : List Int} {t : Ty} (typed :
    Typed (invariant [0]) false (global (application xs ys).globals)
      (application xs ys).program t) :
    t = listTy (xs ++ ys) := by
  have ok : Accurate (invariant [0]) ext (heap xs ys) :=
    accurate Linear.trusted 0 (covered xs ys)
  exact exact_length xs ys ((execute xs ys xs.length ys.length).preserves ok
    (clean xs ys _) (inputs xs ys _) typed)

theorem short_impossible (xs ys : List Int) (nonempty : ys ≠ []) :
    ¬ Typed (invariant [0]) false (global (application xs ys).globals)
        (application xs ys).program (listTy xs) := by
  intro t
  have eq := (List.cons.inj (Ty.data.inj (unique t)).2.2).1
  rw [List.length_append] at eq
  have : 0 < ys.length := by cases ys <;> simp_all
  omega

/-- Replacing the solver by any other trusted one still cannot validate
    the short return type under the inferred bound. -/
theorem reject_short {solve : Solver} (trust : Trusted solve) (fuel : Nat)
    (xs ys : List Int) (nonempty : ys ≠ []) :
    let j := short xs.length ys.length
    validate solve fuel [0] j.globals j.defs j.main j.expected = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact short_impossible xs ys nonempty (linked trust ok (fun _ => 0))

theorem unguarded {inv c Γ n} {p : Fin n → Pat}
    {l r : Fin n → Fin 0 → Expr} {e : Fin n → Expr} {s t}
    (typed : Typed inv c Γ (.abs p (fun _ => 0) l r e) (.arr s t))
    (i : Fin n) {Δ : Bindings} (bind : Pat.Binds (p i) s Δ)
    (known : Facts inv c s Δ) : Typed inv c (Γ.extend Δ) (e i) t := by
  cases typed with
  | abs arms =>
    cases arms i with
    | arm _ go =>
      cases go Δ bind known with
      | guards _ _ _ _ ok => exact ok (fun j => Fin.elim0 j)

theorem unconditional (t : Ty) : invariant [] t := by
  unfold invariant
  split <;> simp

theorem no_facts (c : Bool) (s : Ty) (Δ : Bindings) : Facts (invariant []) c s Δ :=
  fun _ => ⟨unconditional _,fun _ _ => unconditional _⟩

def listAt (x : Int) := Ty.data 0 [] [x]

/-- In the absence of the invariant, a list of length one and a second
    argument at index −1 require constructing a Cons at index zero. -/
theorem needs_bound (Γ : Env) (c : Bool) :
    ¬ Typed (invariant []) c Γ body.erase
      (.arr (listAt 1) (.arr (listAt (-1)) (listAt 0))) := by
  intro t
  have matchOne : Pat.Binds (cons.pattern fun j => j.val+1) (listAt 1)
      [(1,.int 0),(2,listAt 0)] := by
    apply (cons.bindings _ (n := 1)).mpr
    refine ⟨fun _ => 0,rfl,?_,rfl⟩
    intro test m
    obtain rfl := List.mem_singleton.mp m
    exact Int.le_refl 0
  simp only [body,Code.erase] at t
  have first := unguarded t 1 matchOne (no_facts _ _ _)
  change Typed _ _ _ (receive step).erase _ at first
  simp only [receive,Code.erase] at first
  have second := unguarded first 0 (.bind 3 _) (no_facts _ _ _)
  change Typed _ _ _ step.erase _ at second
  cases second with
  | ctor idx τ guard _ =>
    have param : 0 ≤ τ 2 := guard.2 _ (List.mem_singleton_self _)
    have eq : τ 2 + 1 = (0 : Int) := guard.1
    omega

end InvarGenT.Indexed.Append

namespace InvarGenT.Indexed.Append
open Symbolic

theorem must_infer {solve : Solver} (trust : Trusted solve) (fuel : Nat) (G : Globals) :
    (append (add n m)).check solve fuel [] G = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  cases (append (add n m)).sound trust ok with
  | recursive _ _ all _ =>
    let ρ : Val := fun i => if i = 0 then 1 else -1
    exact needs_bound _ _ (all _ ⟨ρ,by simp [append,schema,allHold],rfl⟩)

end InvarGenT.Indexed.Append
