import InvarGenT.Symbolic.Route

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

def fresh (pre : List L.Atom) : Form L → Bool
  | .and p q => fresh pre p && fresh pre q
  | .imp ps p => fresh (pre ++ ps) p
  | .all xs p => (pre.flatMap L.reads).all (fun x => !xs.contains x) && fresh pre p
  | _ => true

theorem fresh_iff (pre : List L.Atom) (p : Form L) : fresh pre p ↔ Safe pre p := by
  induction p generalizing pre <;> simp_all [fresh,Safe]
  exact fun _ => ⟨fun h x a m r => h a m x r,fun h a m x r => h x a m r⟩

def check (k : Constants L) (solve : Request L → Result) (p : Form L) :=
  fresh [] p && verify k solve p

theorem sound {solve : Request L → Result} (trust : Trusted solve) {k : Constants L}
    {p : Form L} (ok : check k solve p) (w : L.World) (ρ : Values L) :
    Holds w ρ p := by
  obtain ⟨s,v⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact verified trust ((fresh_iff _ _).mp s) v w ρ

def Complete (solve : Request L → Result) :=
  (∀ q, ¬ (Request.counter q).Sat → solve (.counter q) = .unsat) ∧
  (∀ p, (Request.model p).Sat → solve (.model p) = .sat)

theorem complete {solve : Request L → Result} (total : Complete solve) (k : Constants L)
    (w : L.World) {p : Form L} (f : fresh [] p) (valid : ∀ v ρ, Holds v ρ p) :
    check k solve p := by
  refine (Bool.and_eq_true _ _).mpr ⟨f,List.all_eq_true.mpr fun q mem => ?_⟩
  have pass := (route_iff k w q).mpr fun v =>
    (split_iff v ((fresh_iff _ _).mp f)).mpr (valid v) q mem
  cases eq : route k q with
  | counter r => rw [eq] at pass; simp [passes,total.1 r pass]
  | model r => rw [eq] at pass; simp [passes,total.2 r pass]

end InvarGenT.Symbolic
