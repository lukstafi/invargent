import JCA.Tiling.Instance

namespace JCA.Tiling.Torus
open TwoObservations TwoObservations.Tree

variable {n m : Nat} {B : Type} {D : Domino B m} {t : Contents n m B}

theorem Glued.cut (h : Glued D t) (q : Request n m) (i : q.Level) (p : Bits)
    (len : p.length = n+n-i.val) :
    t (.cut q i) p = t (.board q.board) (q.path.take i.val ++ p) := by
  have bound := q.bound
  obtain ⟨i,lt⟩ := i
  change p.length = n+n-i at len
  induction i generalizing p with
  | zero => exact h.start q p len
  | succ i ih =>
    let r : q.Index := ⟨i,by omega⟩
    have hi : i < q.path.length := r.isLt
    have step := h.split q r q.path[i] p len
    rw [child,if_pos rfl] at step
    have earlier := ih (q.path[i]::p) (by omega) (by simp; omega)
    change t (.cut q _) p = t (.board q.board) (q.path.take (i+1) ++ p)
    rw [List.take_succ_eq_append_getElem hi,List.append_assoc]
    exact step.symm.trans earlier

theorem Glued.final (h : Glued D t) (q : Request n m) (p : Bits)
    (len : p.length = n+n-q.path.length) :
    t (Torus.final q) p = t (.board q.board) (q.path ++ p) := by
  simpa using h.cut q (Fin.last _) p len

variable (n : Nat) (D : Domino B m)
abbrev Witness := (net n D).Values (Fact n D)

def Linked (e : Link n) (f : Bits → B × B) (g : Bits → B) :=
  observe ((net n D).applyMap e) ((net n D).letters ((net n D).source e) f) =
    (net n D).tiles ((net n D).alphabet ((net n D).target e))
      ((net n D).targetDepth ((net n D).target e)) g

theorem expand_iff (j : Fin n) (f : Bits → B × B) (g : Bits → B) :
    Linked n D (.expand j) f g ↔ ∀ p : Bits, p.length = n+n-1 →
      (f p).1 = g (p++[false]) ∧ (f p).2 = g (p++[true]) :=
  (net n D).siblings (.expand j) f g (fun x => x) (fun _ => rfl)
    (show n+n = n+n-1+1 by have := j.isLt; omega)

theorem project_iff (j : Fin n) (b : Bool) (f : Bits → B × B) (g : Bits → B) :
    Linked n D (.project j b) f g ↔ ∀ p : Bits, p.length = n+n-1 → select b (f p) = g p :=
  (net n D).pointwise (.project j b) f g (select b) (fun _ => rfl) rfl

theorem compare_iff (v : Bool) (c : Carry n) (b : Bool)
    (f : Bits → B × B) (g : Bits → B) :
    Linked n D (.compare v c b) f g ↔
      ∀ p : Bits, p.length = n+n-(c.path false).length → select b (f p) = g p :=
  (net n D).pointwise (.compare v c b) f g (select b) (fun _ => rfl)
    (show n+n-(c.path b).length = n+n-(c.path false).length by rw [c.length])

variable {n D}

def boards (W : Witness n D) : Boards n B := fun j => W.tgt (.board j)

theorem endpoint (W : Witness n D) (v : Bool) (c : Carry n) (b : Bool) (p : Bits)
    (len : p.length = n+n-(c.path false).length) :
    select b (W.src (.adjacent v c) p) = boards W (stage n v) (c.path b ++ p) := by
  have glue := (holds_iff n D W.tgt).mp W.facts
  let q : Request n m := .edge v c b
  have cut := glue.final q p (by rw [show q.path = c.path b from rfl,c.length];exact len)
  exact ((compare_iff n D v c b (W.src (.adjacent v c)) (W.tgt (final q))).mp
    (W.maps (.compare v c b)) p len).trans cut

/-- Recover all layout constraints, even if the two strategies chose
    unrelated private arrays for different occurrences of the same map. -/
theorem recover (W : Witness n D) : Layout D (boards W) := by
  have glue := (holds_iff n D W.tgt).mp W.facts
  constructor
  · intro j b p len
    have half := (project_iff n D j b (W.src (.rotation j)) (W.tgt (.half j b))).mp
      (W.maps (.project j b)) p len
    have pair := (expand_iff n D j (W.src (.rotation j)) (W.tgt (.board j.castSucc))).mp
      (W.maps (.expand j)) p len
    refine (glue.halves j b p len).trans (half.symm.trans ?_)
    cases b
    · exact pair.1
    · exact pair.2
  · intro v c p len
    rw [← endpoint W v c false p len, ← endpoint W v c true p len]
    exact W.legal (.adjacent v c) p len
  · intro i
    have cut := glue.final (.letter i) [] (by simp [Request.path])
    rw [List.append_nil] at cut
    exact cut.symm.trans (glue.initial i)

/-- Store each named subtree by taking its actual address prefix. -/
def contents (m : Nat) (W : Boards n B) : Contents n m B
  | .board j => W j
  | .half j b => fun p => W j.succ (b::p)
  | .cut q i => fun p => W q.board (q.path.take i.val ++ p)
  | .sibling q i => fun p => W q.board (q.path.take i.val ++ ((!q.path[i.val])::p))
  | .block _ _ => fun _ => W 0 []

theorem contents_final (W : Boards n B) (q : Request n m) (p : Bits) :
    contents m W (final q) p = W q.board (q.path ++ p) := by
  simp [contents,final]

theorem glued_of_pins {W : Boards n B} (pins : ∀ i : Fin m, W 0 (pin n i.val) = D.word i) :
    Glued D (contents m W) where
  halves _ _ _ _ := rfl
  start _ _ _ := rfl
  split q i b p _ := by
    unfold child
    split
    · rename_i eq
      subst b
      change W q.board (q.path.take i.val ++ q.path[i.val]::p) =
        W q.board (q.path.take (i.val+1) ++ p)
      rw [List.take_succ_eq_append_getElem i.isLt,List.append_assoc]
      rfl
    · rename_i ne
      have eq : b = !q.path[i.val] := by cases b <;> cases a : q.path[i.val] <;> simp_all
      rw [eq];rfl
  initial i := by rw [contents_final,List.append_nil];exact pins i

def pairs (W : Boards n B) : Source n → Bits → B × B
  | .rotation j, p => (W j.castSucc (p++[false]), W j.castSucc (p++[true]))
  | .adjacent v c, p => (W (stage n v) (c.path false ++ p), W (stage n v) (c.path true ++ p))

def supply {W : Boards n B} (ok : Layout D W) : Witness n D where
  src := pairs W
  tgt := contents m W
  legal s p len := by
    cases s with
    | rotation => trivial
    | adjacent v c => exact ok.edges v c p len
  maps e := by
    cases e with
    | expand j =>
      exact (expand_iff n D j (pairs W (.rotation j)) (W j.castSucc)).mpr (fun _ _ => ⟨rfl,rfl⟩)
    | project j b =>
      refine (project_iff n D j b (pairs W (.rotation j)) (contents m W (.half j b))).mpr ?_
      intro p len
      cases b <;> exact (ok.rotate j _ p len).symm
    | compare v c b =>
      refine (compare_iff n D v c b (pairs W (.adjacent v c))
        (contents m W (final (.edge v c b)))).mpr ?_
      intro p _
      rw [contents_final]
      cases b <;> rfl
  facts := (holds_iff n D _).mpr (glued_of_pins ok.initial)

theorem arrays_iff (D : Domino B m) (n : Nat) :
    Nonempty ((net n D).Arrays (Fact n D)) ↔ ∃ G, D.Tiled n G := by
  constructor
  · rintro ⟨w⟩
    exact ⟨_,(recover w.values).tiled⟩
  · rintro ⟨_,ok⟩
    exact ⟨(supply ok.layout).arrays⟩

/-- A tuple-pattern answer exists exactly for the tilable tori.
    Both premises have a common ground input, regardless of the word. -/
theorem tiling_iff (n : Nat) (D : Domino B m) :
    (∃ (X : Type) (P : (net n D).Tuple X), P.Answer (Fact n D)) ↔ ∃ G, D.Tiled n G :=
  (Net.compatible_iff (Fact n D) (ranks n D)).trans (arrays_iff D n)

theorem common_iff (n : Nat) (D : Domino B m) :
    (∃ (X : Type) (P : (net n D).Tuple X), P.Common (Fact n D)) ↔ ∃ G, D.Tiled n G :=
  (Net.common_iff (Fact n D) (ranks n D)).trans (arrays_iff D n)

end JCA.Tiling.Torus
