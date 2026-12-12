import JCA.LinearExamples.Solve

namespace JCA.LinearExamples.Controls
open Pattern Certificate

def rank (b : Bool) : Nat := if b then 1 else 0
def A : Alphabet rank := ⟨.node false Fin.elim0,false,true,Bool.false_ne_true⟩
def letters := [false,true]
theorem all : ∀ s, s ∈ letters := by decide

def a {X : Type} : Pattern rank X := node false Fin.elim0
def f {X : Type} (p : Pattern rank X) : Pattern rank X := node true (fun _ => p)

def first (i : Fin 2) : Prop := i.val = 0
instance : DecidablePred first := fun i => inferInstanceAs (Decidable (i.val = 0))

def goal : Constraint rank (Fin 2) := [⟨hole 1,f (hole 0)⟩]
def body : Tuple rank 2 1 := fun i => if first i then hole 0 else f (hole 0)

def sample (x y : Pattern rank Bool) : Fin 2 → Pattern rank Bool :=
  fun i => if first i then x else y

/-- The blank is a in the first completion and f(a) in the second. -/
def good : Samples rank (Fin 2) Bool :=
  [sample a (f (hole false)),sample (f a) (f (hole false))]

def clash := [sample a (f (f (hole false)))]
def repeatBlank := [sample (hole false) (hole false)]
def separate := [sample (hole false) (hole true)]

theorem independent : Independent (names 2) good := by
  simp [Independent,good,Restricted.Linear]
  decide

theorem accepts_good : verify first [] goal good body = true := by decide

theorem rejected : ¬ Prefix first [] goal clash := by
  intro yes
  exact Bool.false_ne_true ((by decide : screen [] goal clash = false).symm.trans
    (screen_of [] goal clash A yes))

theorem split :
    verify first [] goal separate body = true ∧ verify first [] goal repeatBlank body = false := by
  decide

theorem impossible : ¬ Plain [] goal repeatBlank := by
  rw [plain_iff A]
  intro yes
  exact Bool.false_ne_true ((by decide : screen [] goal repeatBlank = false).symm.trans
    (screen_of [] goal repeatBlank A yes))

theorem blank_boundary : Plain [] goal separate ∧ ¬ Plain [] goal repeatBlank := by
  have h := verified first [] goal separate A Controls.split.1
  exact ⟨⟨_,_,h.2⟩,impossible⟩

/-- Completing both examples with a single assignment to their blank
    name would have forced a = f(a). -/
theorem no_common_blank :
    ¬ ∃ ρ : Bool → Tree rank, ∀ e ∈ good, Holds goal (fun i => (e i).eval ρ) := by
  rintro ⟨ρ,ok⟩
  have fixed (t : Pattern rank Bool) (m : sample t (f (hole false)) ∈ good) :
      ρ false = eval ρ t := by
    have h := ok _ m _ (List.mem_singleton.mpr rfl)
    change Tree.node (rank := rank) true (fun _ => ρ false) =
      Tree.node true (fun _ => eval ρ t) at h
    exact congrFun (eq_of_heq (Tree.node.inj h).2) ⟨0,by decide⟩
  have bad := (fixed a (.head _)).symm.trans (fixed (f a) (.tail _ (.head _)))
  exact Bool.false_ne_true (Tree.node.inj bad).1

private def parameter : Pattern rank (Fin (width 2 good)) := .hole ⟨0,by decide⟩
-- The unary argument list is built by the finite product in Decision.tuples.
private def candidate : Tuple rank 2 (width 2 good) :=
  Fin.cases parameter (Fin.cases (.node true (Fin.cases parameter Fin.elim0)) Fin.elim0)

private theorem hit : find letters first [] goal good = some (2,candidate) := by rfl

/-- The enumerator first finds (p,f(p)) at height two. -/
theorem first_level : (find letters first [] goal good).map Prod.fst = some 2 := by
  rw [hit]; rfl

def expected : Constraint rank (Fin 2 ⊕ Fin (width 2 good)) :=
  [⟨.hole (.inl 0),.hole (.inl 0)⟩,⟨.hole (.inl 1),f (.hole (.inl 0))⟩]

theorem emitted : solve letters first [] goal good = some expected := by
  have eq : candidate = fun i => if first i then parameter else f parameter := by
    funext i
    cases i using Fin.cases
    · rfl
    · rename_i j
      cases j using Fin.cases
      · change node (rank := rank) true (Fin.cases parameter Fin.elim0) = f parameter
        unfold f
        congr 1
        funext i
        have h : i = ⟨0,by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        rw [h]; rfl
      · exact Fin.elim0 ‹_›
  rw [solve,hit,eq]
  rfl

theorem synthesized :
    Valid first expected ∧ Ordinary [] goal (projects expected) ∧ Covers good (projects expected) :=
  solve_sound letters first [] goal good all A emitted

/-- The consistency screen cannot tell whether y is a legal output.
    If y is universal it must be possible to give it the value a. -/
theorem wrong_prefix : screen [] goal good = true ∧
    ¬ Prefix (fun i => i.val = 1) [] goal good := by
  refine ⟨by decide,?_⟩
  intro yes
  obtain ⟨H,P,fresh,ok,_⟩ := (prefix_iff A _ _ _ _).mp yes
  obtain ⟨x,eq,_⟩ := fresh 1 rfl
  let ρ := fun _ : H => A.base
  have result := (ok ()).2 _ ⟨ρ,fun _ => rfl⟩ (by simp [Holds])
  have impossible := result _ (List.mem_singleton.mpr rfl)
  change eval ρ (P 1) = Tree.node true (fun _ => eval ρ (P 0)) at impossible
  rw [eq,eval] at impossible
  exact Bool.false_ne_true (Tree.node.inj impossible).1

end JCA.LinearExamples.Controls
