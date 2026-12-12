import InvarGenT.Symbolic.Split

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

structure Constants (L : Language) where
  stable : L.Atom → Bool
  sound : ∀ a, stable a → ∀ (w v : L.World) ρ, L.holds w ρ a ↔ L.holds v ρ a

def groundAtoms (k : Constants L) : Form L → Bool
  | .top => true
  | .atom a => k.stable a
  | .and p q => groundAtoms k p && groundAtoms k q
  | .imp ps q => ps.all k.stable && groundAtoms k q
  | _ => false

def unquantified : Form L → Bool
  | .top | .atom _ => true
  | .and p q => unquantified p && unquantified q
  | .imp _ q => unquantified q
  | _ => false

theorem world_irrelevant (k : Constants L) {p : Form L} (fixed : groundAtoms k p)
    (w v : L.World) (ρ : Values L) : Holds w ρ p ↔ Holds v ρ p := by
  induction p with
  | atom a => exact k.sound a fixed w v ρ
  | top => simp
  | and p q ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp fixed
    exact and_congr (ih a) (jh b)
  | imp ps q ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp fixed
    apply imp_congr _ (ih b)
    have same := fun x m => k.sound x (List.all_eq_true.mp a x m) w v ρ
    exact ⟨fun h x m => (same x m).mp (h x m),fun h x m => (same x m).mpr (h x m)⟩
  | _ => contradiction

inductive Request (L : Language) where
  | counter (q : Query L)
  | model (body : Form L)

def Request.Sat : Request L → Prop
  | .counter q => ∃ w ρ, atoms w ρ q.premises ∧ ¬ Holds w ρ q.goal
  | .model p => ∃ w ρ, Holds w ρ p

def Request.Pass : Request L → Prop
  | .counter q => ¬ (Request.counter q).Sat
  | .model p => (Request.model p).Sat

def closed (xs : List Name) (p : Form L) := p.free.all (xs.contains ·)

/-- A direct SAT query can witness a closed requirement only when its
    value cannot vary with global coordinates. For scheme inhabitation
    these coordinates are already existential. -/
def route (k : Constants L) (q : Query L) : Request L :=
  match q.universal,q.premises,q.goal with
  | [],[],.ex xs p =>
    if closed xs p && groundAtoms k p then .model p else .counter q
  | [],[],.satEx xs p =>
    if closed xs p && unquantified p then .model p else .counter q
  | _,_,_ => .counter q

theorem counter_iff (q : Query L) :
    (Request.counter q).Pass ↔ ∀ w, q.Valid w := by
  constructor
  · exact fun no w ρ h => Classical.byContradiction fun bad => no ⟨w,ρ,h,bad⟩
  · rintro all ⟨w,ρ,h,bad⟩
    exact bad (all w ρ h)

theorem closed_write {xs : List Name} {p : Form L} (c : closed xs p)
    (w : L.World) (ρ τ : Values L) :
    Holds w (write xs ρ τ) p ↔ Holds w τ p := by
  apply Form.agree
  intro x mem
  exact write_in _ _ (List.contains_iff.mp (List.all_eq_true.mp c x mem))

theorem route_iff (k : Constants L) (base : L.World) (q : Query L) :
    (route k q).Pass ↔ ∀ w, q.Valid w := by
  obtain ⟨us,ps,g⟩ := q
  cases us with
  | cons => exact counter_iff _
  | nil =>
    cases ps with
    | cons => exact counter_iff _
    | nil =>
      cases g with
      | ex xs p =>
        simp only [route]
        split
        · rename_i test
          obtain ⟨c,stable⟩ := Bool.and_eq_true _ _ |>.mp test
          constructor
          · rintro ⟨w,τ,h⟩ v ρ _
            exact ⟨τ,(closed_write c v ρ τ).mpr ((world_irrelevant k stable _ _ _).mp h)⟩
          · intro valid
            obtain ⟨τ,h⟩ := valid base L.base (by simp [atoms])
            exact ⟨_,_,h⟩
        · exact counter_iff _
      | satEx xs p =>
        simp only [route]
        split
        · rename_i test
          obtain ⟨c,_⟩ := Bool.and_eq_true _ _ |>.mp test
          constructor
          · rintro ⟨w,τ,h⟩ _ ρ _
            exact ⟨w,τ,(closed_write c w ρ τ).mpr h⟩
          · intro valid
            obtain ⟨w,τ,h⟩ := valid base L.base (by simp [atoms])
            exact ⟨_,_,h⟩
        · exact counter_iff _
      | _ => exact counter_iff _

inductive Result where
  | sat
  | unsat
  | unknown
deriving DecidableEq

/-- Only the polarity used for acceptance needs to be trusted. -/
def Trusted (solve : Request L → Result) :=
  (∀ q, solve (.counter q) = .unsat → ¬ (Request.counter q).Sat) ∧
  (∀ p, solve (.model p) = .sat → (Request.model p).Sat)

def passes (solve : Request L → Result) (r : Request L) : Bool :=
  match r with
  | .counter _ => solve r == .unsat
  | .model _ => solve r == .sat

theorem accepted {solve : Request L → Result} (trust : Trusted solve)
    {r : Request L} (yes : passes solve r) : r.Pass := by
  cases r with
  | counter q => exact trust.1 q (eq_of_beq yes)
  | model p => exact trust.2 p (eq_of_beq yes)

def verify (k : Constants L) (solve : Request L → Result) (p : Form L) :=
  (split p).all fun q => passes solve (route k q)

theorem verified {solve : Request L → Result} (trust : Trusted solve)
    {k : Constants L} {p : Form L} (safe : Safe [] p) (ok : verify k solve p)
    (w : L.World) (ρ : Values L) : Holds w ρ p := by
  apply (split_iff w safe).mp _ ρ
  intro q mem
  exact (route_iff k w q).mp (accepted trust (List.all_eq_true.mp ok q mem)) w

end InvarGenT.Symbolic
