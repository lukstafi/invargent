import InvarGenT.Native.Guard

namespace InvarGenT.Native.Guard
open Runtime Controls Formula

/-- The source writes the lower endpoint as the sum of two signed
    literals. Both literals are strictly inside the larger range. -/
def lower (w : Nat) := Expr.add (.lit (-(2^w))) (.lit (-(2^w)))

def checkedBody (w : Nat) := Expr.letIn (.bind 3) sum
  (.assertLe (lower w) (.var 3)
    (.assertLe (.var 3) (.lit (2^(w+1)-1))
      (.ctor pick (fun _ => .var 3))))

def written (w : Nat) := single (.bind 0) 0 Fin.elim0 Fin.elim0 (checkedBody w)

def writtenItem (w : Nat) (dom : Int → Prop) :=
  Item.define (.bind 1) (scheme dom) (written w) [(1,scheme dom)]

variable {n : Int} {w : Nat} {t : Ty} {dom : Int → Prop}

private theorem result (typed : Typed plain false (empty.extend [(0,.int n)]) sum t) :
    t = .int (n+n) := by
  cases typed with
  | add l r =>
    cases l with
    | var first =>
      cases r with
      | var second =>
        simp [Env.extend] at first second
        rw [first,second]

private theorem min_eq (w : Nat) : -(2^w : Int) + -(2^w) = -(2^(w+1)) := by
  rw [Int.pow_succ]
  omega

/-- The constructor itself recovers n ≤ 0. The two explicit checks
    recover the remaining signed range without any language extension. -/
theorem explicit_iff :
    Typed plain true empty (written w) (.arr (.int n) seed) ↔ limited w n := by
  constructor
  · intro h
    cases h with
    | abs arms =>
      cases arms 0 with
      | arm _ go =>
        cases go _ (.bind 0 _) (fun _ => ⟨trivial,fun _ _ => trivial⟩) with
        | guards _ _ _ _ used =>
          cases used (fun i => Fin.elim0 i) with
          | letIn val arm =>
            cases result val
            cases arm with
            | arm _ inner =>
              cases inner _ (.bind 3 _) (by intro bad; cases bad) with
              | guards _ _ _ _ pass =>
                cases pass (fun j => Fin.elim0 j) with
                | assertLe lower temp le rest =>
                  cases lower with
                  | add a b =>
                    cases a
                    cases b
                    cases temp with
                    | var idx =>
                      simp [Env.extend] at idx
                      rw [idx,min_eq,Int.pow_succ] at le
                      cases rest with
                      | assertLe _ _ _ make =>
                        cases make with
                        | ctor _ _ nonpos fields =>
                          cases fields ⟨0,by decide⟩ with
                          | var eq =>
                            simp [Env.extend,pick] at eq nonpos
                            unfold limited
                            omega
  · rintro ⟨lo,hi⟩
    apply Judgment.abs
    intro i
    refine .arm (.inr (.bind _ _)) ?_
    intro Δ b _
    cases b
    refine .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
    intro _
    refine .letIn (.add (.var (t := .int n) rfl) (.var (t := .int n) rfl))
      (.arm (.inr (.bind _ _)) ?_)
    intro Δ b _
    cases b
    refine .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ?_
    intro _
    have p : (0:Int) < 2^(w+1) := Int.pow_pos (by decide)
    exact .assertLe (.add (.lit _) (.lit _)) (.var (t := .int (n+n)) rfl) (by omega)
      (.assertLe (.var (t := .int (n+n)) rfl) (.lit _) (by omega)
        (.ctor (k := pick) () (n+n) (by change n+n ≤ 0; omega) (fun _ => .var rfl)))

theorem explicit_contract (inhabited : ∃ n, dom n) :
    Item.OK plain empty (writtenItem w dom) ↔
    Item.OK plain empty ((Config.mk (w+1) true).item (packItem dom)) := by
  rw [bound_iff inhabited]
  constructor
  · intro ok
    cases ok with
    | define _ _ _ typed _ => exact fun i hi => explicit_iff.mp (typed _ ⟨i,hi,rfl⟩)
  · intro h
    obtain ⟨k,hk⟩ := inhabited
    refine .define (.inl trivial) ⟨_,k,hk,rfl⟩ (fun _ _ => .bind _ _) ?_ ?_
    · rintro _ ⟨i,hi,rfl⟩
      exact explicit_iff.mpr (h i hi)
    · intro a mem
      obtain rfl := List.mem_singleton.mp mem
      exact (variable_publication ..).mpr (fun _ hi => hi)

theorem explicit_checked (h : limited w n) :
    Checked Valid plain empty [writtenItem w (limited w), seedItem n, answerItem] := by
  have sat : ∃ i, limited w i := ⟨n,h⟩
  have first := (explicit_contract sat).mpr ((bound_iff sat).mpr (fun _ hi => hi))
  refine ⟨Or.inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr first)),?_,?_,trivial⟩
  · apply Or.inr
    rw [ideal_iff,Item.goal_iff]
    simpa only [Config.no_item] using seed_ok ⟨w+1,false⟩ h
  · apply Or.inr
    rw [ideal_iff,Item.goal_iff]
    simpa only [Config.no_item] using answer_ok (limited w) n ⟨w+1,false⟩

end InvarGenT.Native.Guard
