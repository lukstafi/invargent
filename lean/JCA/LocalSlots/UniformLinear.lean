import JCA.LocalSlots.Compression

namespace JCA.LocalSlots.Linear
open Programs Pattern Branching Restricted

variable {S X H B : Type} {r : S → Nat} (P : Program r X) {d : Nat}

attribute [local instance] Decision.termEq
variable [DecidableEq S] (syms : Roster S)
    [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

/-- At this explicit stage the same training process is complete for
    linear tuples. It remains sound for all separated declarations. -/
def cache (r : S → Nat) (syms : Roster S) (d : Nat) :=
  Learn.stage syms (catalog r syms d) (age r syms d + 1)

theorem clean {xs : Packet r} (mem : xs ∈ cache r syms d) : Packet.Valid xs :=
  (Learn.invariant syms _ mem).1.1

theorem complete (lin : Independent P) (ht : Bounded P d) {q : X → P.Term H} (ok : Accept P q) :
    (pick P (cache r syms d)).isSome = true := by
  obtain ⟨xs,good,b,h⟩ := packet_small P syms lin ht ok
  obtain ⟨ys,m,le⟩ := Learn.learned syms _ good b
  have rel := (fits_iff ..).mp h
  refine (present P).mpr ⟨clear_of_accept P ok,ys,m,(fits_iff ..).mpr fun i => ?_⟩
  exact ⟨Nat.le_trans (le i).1 (rel i).1,fun e => (rel i).2 ((le i).2 e)⟩

theorem exact_run (lin : Independent P) (ht : Bounded P d) :
    Machine.run (cache r syms d) P = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion := by
  refine ⟨Learn.early P syms _ _ (independent_apart P lin),?_⟩
  rw [Machine.agrees,Equivalence.raw syms (fun _ _ => False) (fun _ => True),← exists_iff]
  exact fun ⟨_,_,ok⟩ => complete P syms lin ht ok

theorem typed [DecidableEq X] (sep : NoCross P) {q}
    (e : LocalSlots.solve P (cache r syms d) = some q)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P syms Γ inv (P.tag q) P.result :=
  (accepts_iff _ _ _ _ _).mp (Learn.sound P (fun _ => clean syms) sep e)

theorem exact_solver [DecidableEq X] (lin : Independent P) (ht : Bounded P d)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (LocalSlots.solve P (cache r syms d)).isSome = true ↔ Core.Inhabits P syms Γ inv := by
  rw [LocalSlots.solve,Option.isSome_map,← Machine.agrees,exact_run P syms lin ht,
    Equivalence.raw syms Γ inv]

theorem recognizes (r : S → Nat) (syms : Roster S) (d : Nat) :
    Recognizes (Machine.reader (cache r syms d)) d := by
  intro X P db dg lin ht clear
  have agree := exact_run P syms lin ht
  rw [Machine.run,(clear_iff P).mpr clear,Bool.true_and] at agree
  simp only [Reader.run,Reader.scan,stream,List.foldr_map]
  exact agree

end JCA.LocalSlots.Linear
