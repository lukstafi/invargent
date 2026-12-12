import JCA.Tiling.Promise
import JCA.Tiling.Signatures

namespace JCA.Tiling.Projection
open Branching TwoObservations

variable {S V X : Type} {r : S → Nat} (P : Padding r)

/-- Decompose only genuine padded pairs. Every other tree can serve
    as an independent leaf in the pointwise binary construction. -/
def combine (l h : Tree r) : Tree r :=
  .node P.f (fun i => if i.val = 0 then l else if i.val = 1 then h else P.alphabet.base)

def send : Term (Tree r) → Tree r
  | .atom => P.alphabet.base
  | .label x => x
  | .fork l h => combine P (send l) (send h)

noncomputable def unpack : Tree r → Term (Tree r)
  | .node g f => by
    classical
    exact if eq : g = P.f then
      if ∀ i, 2 ≤ i.val → f i = P.alphabet.base then
        .fork (unpack (f ⟨0,by rw [eq];exact P.first.isLt⟩))
          (unpack (f ⟨1,by rw [eq];exact P.second.isLt⟩))
      else .label (.node g f)
    else if g = P.a then .atom else .label (.node g f)

theorem unpack_pair (l h : Tree r) :
    unpack P (combine P l h) = .fork (unpack P l) (unpack P h) := by
  classical
  let f : Fin (r P.f) → Tree r :=
    fun i => if i.val = 0 then l else if i.val = 1 then h else P.alphabet.base
  have padded : ∀ i, 2 ≤ i.val → f i = P.alphabet.base := by
    intro i hi
    simp [f,show i.val ≠ 0 by omega,show i.val ≠ 1 by omega]
  change unpack P (.node P.f f) = _
  rw [unpack,dif_pos rfl,if_pos padded]
  rfl

theorem unpack_base : unpack P P.alphabet.base = .atom := by
  classical
  have ne : P.a ≠ P.f := P.alphabet.diff
  change unpack P (.node P.a _) = _
  rw [unpack,dif_neg ne,if_pos rfl]

theorem reassemble (t : Tree r) : send P (unpack P t) = t := by
  induction t with
  | node g f ih =>
    rw [unpack]
    split
    · rename_i eq
      subst g
      split
      · rename_i pad
        rw [send,combine]
        congr 1
        funext i
        split
        · rename_i first
          have same : i = P.first := Fin.ext first
          subst i
          exact ih _
        · split
          · rename_i second
            have same : i = P.second := Fin.ext second
            subst i
            exact ih _
          · exact (pad i (by omega)).symm
      · rfl
    · split
      · rename_i eq
        subst g
        change Tree.node P.a _ = _
        congr 1
        funext i
        exact (P.zeroElim i).elim
      · rfl

theorem null_value (g : V → Tree r) : P.null.eval g = P.alphabet.base := by
  unfold Padding.null
  rw [Pattern.eval]
  change Tree.node P.a _ = Tree.node P.a _
  congr 1; funext i; exact (P.zeroElim i).elim

theorem pair_value (g : V → Tree r) (l h : Pattern r V) :
    (P.pair l h).eval g = combine P (l.eval g) (h.eval g) := by
  rw [Padding.pair,Pattern.eval,combine]
  congr 1
  funext i
  split
  · rfl
  · split
    · rfl
    · exact null_value P _

theorem written_value (f : X → V) (t : Term X) (g : V → Tree r) :
    unpack P ((P.pad.term (write f t)).eval g) =
      observe (fun x => unpack P (g (f x))) t := by
  induction t with
  | label => rfl
  | atom =>
    rw [write,Frames.term]
    change unpack P ((P.null.sub _).eval g) = _
    rw [Padding.sub_null,null_value,unpack_base];rfl
  | fork l h ih jh =>
    rw [write,Frames.term]
    change unpack P (((P.pair _ _).sub _).eval g) = _
    rw [Padding.sub_pair,pair_value,unpack_pair]
    exact congr (congrArg TwoObservations.Tree.fork ih) jh

end JCA.Tiling.Projection

namespace JCA.Tiling
open Branching TwoObservations

variable {S T E C A B G : Type} {r : G → Nat} (P : Padding r)
  {N : Net S T E C A B} {F : N.Facts}

namespace Net.Index
open Projection

variable (J : N.Index F)

noncomputable def given (g : J.V → Tree r) (h : N.Input) :=
  unpack P (g (J.input h))

theorem projected_D (row : Bool) (g : J.V → Tree r) (pre : JCA.Holds (P.rows J.D row) g) :
    N.Premise row (J.given P g) := by
  intro h
  have mem : P.pad.eqn (J.premiseEq row h) ∈ P.rows J.D row :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨h,J.inputs.complete h,rfl⟩,rfl⟩
  have eq := congrArg (unpack P) (pre _ mem)
  simp only [Frames.eqn,premiseEq,written_value] at eq
  exact eq

def filler (o : N.Output (Tree r)) : N.Out → Tree r
  | (.inl k,j) => send P (o.check k j)
  | (.inr e,b) => send P (o.transfer e b)

def fill (x : J.V → Tree r) (o : N.Output (Tree r)) : J.V → Tree r :=
  Fin.addCases (motive := fun _ => Tree r) (fun i => x (Fin.castAdd _ i))
    (fun i => filler P o (J.outputs.items.get i))

theorem preserved (x : J.V → Tree r) (o : N.Output (Tree r)) (i : J.V) (hi : J.U i) :
    J.fill P x o i = x i := by
  let j : Fin J.inputs.items.length := ⟨i.val,hi⟩
  have eq : i = Fin.castAdd J.outputs.items.length j := Fin.ext rfl
  rw [eq,fill,Fin.addCases_left]

theorem filled (x : J.V → Tree r) (o : N.Output (Tree r)) (k : N.Out) :
    J.fill P x o (J.output k) = filler P o k := by
  rw [fill,output,Fin.addCases_right,get_ix]

theorem written_result (f : C × B → N.Input) (x : J.V → Tree r)
    (o : N.Output (Tree r)) (p : N.Expr) :
    (P.pad.term (write (Sum.elim (fun t => J.check (.target t) false) (fun z => J.input (f z))) p)).eval
        (J.fill P x o) =
      send P (observe (Sum.elim o.targets (fun z => J.given P x (f z))) p) := by
  let vars := Sum.elim (fun t => J.check (.target t) false) (fun z => J.input (f z))
  let env := Sum.elim o.targets (fun z => J.given P x (f z))
  change (P.pad.term (write vars p)).eval _ = send _ (observe env p)
  induction p with
  | atom =>
    rw [write,Frames.term]
    change (P.null.sub _).eval _ = _
    rw [Padding.sub_null,null_value];rfl
  | label z =>
    change J.fill P x o (vars z) = send P (env z)
    rcases z with t|z
    · exact J.filled P x o (.inl (.target t),false)
    · exact (J.preserved P x o _ (J.input_U (f z))).trans (reassemble P _).symm
  | fork l h ih jh =>
    rw [write,Frames.term]
    change ((P.pair _ _).sub _).eval _ = _
    rw [Padding.sub_pair,pair_value]
    exact congr (congrArg (combine P) ih) jh

theorem filled_fact (x : J.V → Tree r) (o : N.Output (Tree r)) (p : N.Expr) :
    (P.pad.term (write J.field p)).eval (J.fill P x o) =
    send P (observe (N.read (J.given P x) o.targets) p) := by
  let f : C × B → N.Input := fun z => .raw (.target z.1 z.2)
  have a : J.field = Sum.elim (fun t => J.check (.target t) false) (fun z => J.input (f z)) := by
    funext z;rcases z with t|⟨c,b⟩ <;> rfl
  have e : N.read (J.given P x) o.targets = Sum.elim o.targets (fun z => J.given P x (f z)) := by
    funext z;rcases z with t|⟨c,b⟩ <;> rfl
  rw [a,e,written_result]

theorem filled_C (x : J.V → Tree r) (o : N.Output (Tree r)) (row : Bool)
    (ok : N.Conclusion F row (J.given P x) o) : JCA.Holds (P.rows J.C row) (J.fill P x o) := by
  have data (h) : J.fill P x o (J.input h) = x (J.input h) := J.preserved P x o _ (J.input_U _)
  intro e mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  rcases List.mem_append.mp ha with core|extra
  · obtain ⟨⟨k|h,b⟩,_,rfl⟩ := List.mem_map.mp core
    · have q := congrArg (send P) (ok.check k b)
      by_cases eq : row = k.side <;>
        simpa only [Frames.eqn,conclusionEq,Frames.term,Pattern.eval,check,filled,
          filler,data,eq,if_neg,if_true,if_false,given,reassemble] using q
    · have q := congrArg (send P) (ok.transfer h b)
      cases row <;>
        simpa only [Frames.eqn,conclusionEq,Frames.term,Pattern.eval,check,transfer,filled,
          filler,Bool.false_eq_true,if_true,if_false] using q
  · split at extra
    · rename_i yes
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp extra
      simp only [Frames.eqn,factEq,filled_fact,ok.structureEq yes _ _ p.property]
    · contradiction

theorem branching_sentence (ok : N.Feasible F (Tree r)) (x : J.V → Tree r) :
    ∃ g : J.V → Tree r, (∀ i, J.U i → g i = x i) ∧
      ∀ row, JCA.Holds (P.rows J.D row) g → JCA.Holds (P.rows J.C row) g := by
  obtain ⟨o,all⟩ := ok (J.given P x)
  refine ⟨J.fill P x o,J.preserved P x o,?_⟩
  intro row pre
  have projected := J.projected_D P row _ pre
  have eq : J.given P (J.fill P x o) = J.given P x := by
    funext h
    rw [given,J.preserved P _ _ _ (J.input_U _)]
    rfl
  rw [eq] at projected
  exact J.filled_C P x o row (all row projected)

end Net.Index

namespace Torus

theorem branching_promise {m n : Nat} {D : Domino B m} (J : (net n D).Index (Fact n D))
    (rich : Rich n D) (x : J.V → Tree r) :
    ∃ g : J.V → Tree r, (∀ i, J.U i → g i = x i) ∧
      ∀ row, JCA.Holds (P.rows J.D row) g → JCA.Holds (P.rows J.C row) g :=
  Net.Index.branching_sentence P J (feasible rich (Tree r)) x

end Torus
end JCA.Tiling
