import JCA.Thesis.Quantifiers
import JCA.Thesis.Search

/- An executable side component for finite models. Exhaust the supplied
   carrier lists at the actual quantifier positions. The combination
   theorem for arbitrary positive enumerators does not require these
   lists, nor does this component enumerate the type carrier. -/
namespace JCA.Thesis

variable {S I : Type} {L : Language S} {V Y : S → Type} {M : Model L V}

structure FiniteSide (M : Model L V) where
  init : ∀ s, V s
  values : ∀ s, List (V s)
  all : ∀ s v, v ∈ values s
  eq : ∀ s, DecidableEq (V s)
  pred : ∀ {s} (p : L.pred s) args, Decidable (M.rel p args)

namespace Quantifiers

variable {A : Type} [DecidableEq I] (q : Schedule I) [DecidablePred q.input]
    (values : List A) (test : (I → A) → Bool)

def run : List I → (I → A) → Bool
  | [],r => test r
  | i::xs,r =>
    if q.input i then
      values.all fun v => run xs (write (A := fun _ => A) r i v)
    else values.any fun v => run xs (write (A := fun _ => A) r i v)

theorem run_iff (all : ∀ v, v ∈ values) (xs : List I) (r : I → A) :
    run q values test xs r ↔ Holds (A := fun _ => A) q (fun a => test a) xs r := by
  induction xs generalizing r with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : q.input i
    · simp [run,Holds,h,ih,all]
    · simp [run,Holds,h,List.any_eq_true,ih,all]

theorem check_iff (all : ∀ v, v ∈ values) {xs : List I} (cover : ∀ i, i ∈ xs)
    (init : A) :
    run q values test (orderedNames q xs) (fun _ => init) ↔ q.Wins (fun a => test a) := by
  obtain ⟨mem,ordered⟩ := orderedNames_spec q cover
  rw [run_iff _ _ _ all,single _ _ mem ordered]

end Quantifiers

namespace FiniteSide

variable (d : FiniteSide M) {s : S}

def atom (r : Y s → V s) : Atom L Y s → Bool
  | .eq u v => @decide _ (d.eq s (u.eval M r) (v.eval M r))
  | .rel p args => @decide _ (d.pred p (fun i => (args i).eval M r))

def formula (A : Pure L Y s) (r : Y s → V s) := A.all (d.atom r)

theorem formula_iff (A : Pure L Y s) (r : Y s → V s) :
    d.formula A r ↔ A.Holds M r := by
  rw [formula,List.all_eq_true,Pure.Holds]
  apply forall_congr'
  intro a
  cases a <;> simp [atom,Atom.Holds]

variable (q : Query L s)

def namesDec : DecidableEq (q.names s) := fun x y =>
  if h : q.q.time x = q.q.time y then .isTrue (q.linear h)
    else .isFalse (fun e => h (congrArg q.q.time e))

def check (test : (q.names s → V s) → Bool) : Bool :=
  letI := namesDec q
  letI := q.dec
  Quantifiers.run q.q (d.values s) test (Quantifiers.orderedNames q.q q.vars)
    (fun _ => d.init s)

theorem check_iff (test : (q.names s → V s) → Bool) :
    d.check q test ↔ q.q.Wins (fun r => test r) := by
  letI := namesDec q
  letI := q.dec
  exact Quantifiers.check_iff _ _ _ (d.all s) q.cover _

/-- An all-universal call asks for relevance and nonvacuity. The second
    test negates the statement that the premise is false on every row. -/
def decideQuery :=
  if q.premise.isEmpty then d.check q (d.formula q.conclusion)
  else (!(d.check q fun r => !(d.formula q.premise r))) &&
    d.check q (fun r => !(d.formula q.premise r) || d.formula q.conclusion r)

theorem decideQuery_iff : d.decideQuery q ↔ q.Positive M := by
  unfold decideQuery
  split
  · rename_i empty
    have top : Pure.Holds M q.premise = (fun _ => True) := by
      funext r
      rw [List.isEmpty_iff.mp empty]
      simp [Pure.Holds]
    have eq : (fun r => d.formula q.conclusion r = true) = Pure.Holds M q.conclusion :=
      funext (fun r => propext (d.formula_iff q.conclusion r))
    rw [check_iff,eq,Query.Positive,top,← Schedule.closed _ (d.init s)]
  · rename_i nonempty
    have all := q.shape.resolve_left (fun eq => nonempty (by simp [eq]))
    have iffAll (P : (q.names s → V s) → Prop) : q.q.Wins P ↔ ∀ r, P r := by
      constructor
      · rintro ⟨f,l,ok⟩ r
        have same : f r = r := funext (fun i => l.copy r i (all i))
        exact same ▸ ok r
      · exact fun h => ⟨id,⟨fun _ _ _ => rfl,fun _ _ i no => (no (all i)).elim⟩,h⟩
    have positive : q.Positive M ↔ Live (q.premise.Holds M) (q.conclusion.Holds M) := by
      constructor
      · rintro ⟨_,win,⟨r,hr,_⟩,rel⟩
        exact ⟨⟨r,hr⟩,fun a ha => rel a ⟨ha,(iffAll _).mp win a⟩⟩
      · rintro ⟨⟨r,hr⟩,rel⟩
        exact ⟨fun _ => True,(iffAll _).mpr (fun _ => trivial),⟨r,hr,trivial⟩,
          fun a ha => rel a ha.1⟩
    rw [positive,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      Ne,check_iff,check_iff,iffAll,iffAll]
    simp [Live,Bool.eq_false_iff,d.formula_iff,Classical.or_iff_not_imp_left]

def probe : Probe L := fun _ c _ => d.decideQuery c

theorem exact : d.probe.Exact M := by
  intro s c
  exact ⟨fun h => (d.decideQuery_iff c).mp h.choose_spec,
    fun h => ⟨0,(d.decideQuery_iff c).mpr h⟩⟩

end FiniteSide
end JCA.Thesis

namespace JCA.Thesis.FiniteSide

variable {S K X : Type} {F : Signature S K} {L : Language S} {V Y : S → Type}
    {M : Model L V} (d : FiniteSide M)

theorem batch_zero {sorts : List S} (cover : ∀ s, s ∈ sorts) (b : Option (Batch L)) :
    d.probe.batch sorts 0 b ↔ Accepted M b := by
  cases b with
  | none => simp [Probe.batch,Accepted]
  | some b =>
    simp only [Probe.batch,List.all_eq_true,Probe.seen_iff,probe,d.decideQuery_iff]
    exact ⟨fun h s => (h s (cover s)).choose_spec.2,
      fun h s _ => ⟨0,Nat.le_refl _,h s⟩⟩

theorem ready_zero {sorts : List S} (cover : ∀ s, s ∈ sorts) (xs : Checks L) :
    d.probe.ready sorts 0 xs ↔ xs.Pass M := by
  simp only [Probe.ready,List.all_eq_true,d.batch_zero cover,Checks.Pass]

def verify (alg : Engine F L) (P : Policy F L X Y) (B : Branches F L X Y)
    (A : Formula F L X Y) (w : Witness F L X Y) :=
  d.probe.ready P.sorts 0 (P.compile B A w alg)

/-- For finite side models both positive and negative checking results
    are conclusive for this presentation and this witness tuple. -/
theorem verify_iff {alg : Engine F L} (ok : alg.Correct M)
    (P : Policy F L X Y) (B : Branches F L X Y)
    (A : Formula F L X Y) (w : Witness F L X Y) :
    d.verify alg P B A w ↔ P.Admissible M B A w :=
  (d.ready_zero P.allSorts _).trans (P.compile_iff M B A w alg ok)

end JCA.Thesis.FiniteSide
