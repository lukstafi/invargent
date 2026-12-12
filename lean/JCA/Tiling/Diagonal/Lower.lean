import JCA.Tiling.Diagonal.Subterms

namespace JCA.Tiling.Diagonal
open TwoObservations
open Binary.Signature (arity)

variable {n : Nat} {X : Type}

theorem columns (W : Values n) (x y : Bits)
    (lx : x.length = n+1) (ly : y.length = n+1)
    (same : walk (Torus.screen (n+1) domino W.tgt (.board 0)) x =
      walk (Torus.screen (n+1) domino W.tgt (.board 0)) y) : x = y := by
  have equal := congrArg (fun t => walk t x) same
  let f := fun p => TwoObservations.Tree.label
    (Net.Input.raw (N := NetworkAt n) (.target 0 (W.tgt (.board 0) p)))
  change walk (walk (render (n+1+(n+1)) f) x) x = walk (walk (render (n+1+(n+1)) f) y) x at equal
  rw [← walk_append,← walk_append,walk_render _ _ _ (by simp [lx]),
      walk_render _ _ _ (by simp [lx,ly])] at equal
  have label : W.tgt (.board 0) (x++x) = W.tgt (.board 0) (y++x) := by
    simpa [f] using equal
  have bit := congrArg Prod.fst label
  rw [forced W x x lx lx,forced W y x ly lx] at bit
  exact (of_decide_eq_true (bit.symm.trans (decide_eq_true rfl))).symm

variable {P : (NetworkAt n).Tuple X}

theorem distinct (ok : P.Answer (Extra n)) (x y : Bits)
    (lx : x.length = n+1) (ly : y.length = n+1)
    (same : walk (P.outputs.check (.target (.board 0)) false) x =
      walk (P.outputs.check (.target (.board 0)) false) y) : x = y := by
  let N := NetworkAt n
  let o := P.outputs.sub P.freeze
  have tests : N.Tests (Extra n) o := (N.relevant_iff _ _).mp (P.strategy _ ok)
  let u := o.check (.target (.board 0)) false
  have equal : walk u x = walk u y := by
    unfold u o Net.Output.sub
    simp only [P.frozen,same]
  have test : observe (N.view false) u =
      perfect (N.marker (.target (.board 0)) false) (N.depth (.target (.board 0))) :=
    (tests false).check (.target (.board 0)) false
  have eq : walk (observe (N.view true) u) x = walk (observe (N.view true) u) y := by
    rw [Net.visible _ _ _ _ test,Net.visible _ _ _ _ test,equal]
  let a := tests.arrays
  have read : observe (N.view true) u =
      Torus.screen (n+1) domino a.values.tgt (.board 0) :=
    (N.read_tiles _ _ (a.tgtTyped (.board 0))).choose_spec
  rw [read] at eq
  exact columns a.values x y lx ly eq

/-- A DAG cover lists a value for every reachable subterm. Repeated
    appearances of a single shared node cost only one list entry. -/
def Covers (nodes : List (Pattern arity X)) (p : Pattern arity X) :=
  ∀ path, descend p path ∈ nodes

/-- Even after arbitrary sharing, the first checker of board zero
    contains at least 2^(n+1) distinct subterms. The proof applies to
    every fresh answer pattern, including those with nuisance parameters. -/
theorem lower {J : (NetworkAt n).Index (Extra n)}
    {p : J.V → Pattern arity X} (fresh : Fresh J.U p) (answer : Answers J.D J.C (inst p))
    (nodes : List (Pattern arity X)) (cover : Covers nodes (p (J.check (.target (.board 0)) false))) :
    2^(n+1) ≤ nodes.length := by
  let t := p (J.check (.target (.board 0)) false)
  apply length_of_injection nodes (fun i => descend t (address (n+1) i.val))
    (fun i => cover _)
  intro i j same
  have read := congrArg parse same
  rw [← walk_parse,← walk_parse] at read
  have eq := distinct (J.to_tuple p fresh answer) _ _ (address_length _ i.val)
    (address_length _ j.val) read
  have value := congrArg unsigned eq
  rw [address_value _ _ i.isLt,address_value _ _ j.isLt] at value
  exact Fin.ext value

theorem exponential (n : Nat) :
    let J := family n
    HasPrefixAnswer J.U J.D J.C ∧
    ∀ (X : Type) (p : J.V → Pattern arity X), Fresh J.U p → Answers J.D J.C (inst p) →
      ∀ nodes, Covers nodes (p (J.check (.target (.board 0)) false)) → 2^(n+1) ≤ nodes.length :=
  ⟨positive_answer n, fun _ _ fresh ans nodes cover => lower fresh ans nodes cover⟩

end JCA.Tiling.Diagonal
