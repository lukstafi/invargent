import JCA.LocalSlots.Converge
import JCA.LocalSlots.Reader
import JCA.LocalSlots.Vocabulary

namespace JCA.LocalSlots.Learn
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {ps : List (Profile r)}
    {xs ys : Packet r} {table : List (Packet r)} {m n : Nat}

attribute [local instance] Decision.termEq
variable [DecidableEq S]

variable (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def Allowed (ps : List (Profile r)) := ∀ x, profile P x ∈ ps

theorem fits_program {q : X → P.Term Nat} (h : BelowPacket ys (packet P q)) :
    applicable P ys = true := by
  rw [applicable,fits_iff]
  intro i
  have hi := h i
  simp only [packet,count,fiber,List.filter_map,List.length_map,Function.comp_def,entry] at hi
  exact hi

theorem complete (ready : Ready ps table) (sep : Restricted.NoCross P)
    (allow : Allowed P ps) {q : X → P.Term H} (ok : Restricted.Accept P q) :
    (pick P table).isSome = true := by
  classical
  let t := numbered P.xs q
  have valid := Packet.valid P sep (number_accept P ok)
  have over : Over ps (packet P t) := by
    intro x m
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact allow y
  obtain ⟨ys,m,h⟩ := ready.2 _ ⟨valid,over⟩
  exact (present P).mpr ⟨clear_of_accept P ok,ys,m,fits_program P h⟩

theorem sound [DecidableEq X] (valid : ∀ xs ∈ table, Packet.Valid xs)
    (sep : Restricted.NoCross P) {q} (e : solve P table = some q) :
    Restricted.Accept P q := by
  obtain ⟨xs,h,rfl⟩ := Option.map_eq_some.mp e
  obtain ⟨clear,m,test⟩ := picked P h
  exact Packet.use P (valid _ m) sep clear test

theorem run_sound (valid : ∀ xs ∈ table, Packet.Valid xs)
    (sep : Restricted.NoCross P) (syms : Roster S)
    (h : Machine.run table P = true) :
    HasPrefixAnswer P.univ P.premise P.conclusion := by
  classical
  obtain ⟨xs,f⟩ := Option.isSome_iff_exists.mp ((Machine.agrees table P).mp h)
  have ok := sound P valid sep (Option.map_eq_some.mpr ⟨xs,f,rfl⟩)
  rw [Restricted.Equivalence.raw syms (fun _ _ => False) (fun _ => True),
    ← Restricted.exists_iff]
  exact ⟨_,_,ok⟩

theorem exact_run (ready : Ready ps table) (sep : Restricted.NoCross P)
    (allow : Allowed P ps) (syms : Roster S) :
    Machine.run table P = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion := by
  refine ⟨run_sound P (fun _ m => (ready.1 _ m).1) sep syms,?_⟩
  rw [Machine.agrees,Restricted.Equivalence.raw syms (fun _ _ => False) (fun _ => True),
    ← Restricted.exists_iff]
  exact fun ⟨_,_,ok⟩ => complete P ready sep allow ok

/-- All intermediate tables are sound, including on queries outside
    the training profiles. No bound or convergence assumption needed. -/
theorem early (syms : Roster S) (ps : List (Profile r)) (n : Nat)
    (sep : Restricted.NoCross P) (h : Machine.run (stage syms ps n) P = true) :
    HasPrefixAnswer P.univ P.premise P.conclusion :=
  run_sound P (fun _ m => (invariant syms ps m).1.1) sep syms h

variable (r) (syms : Roster S) (d : Nat)

/-- One numerical stage works simultaneously for every program at
    fixed height and alphabet. The reader still needs the initial
    check on hidden indices. -/
theorem eventually_exact : ∃ k, ∀ n, k ≤ n →
    (Machine.reader (stage syms (catalog r syms d) n)).Recognizes d := by
  obtain ⟨k,h,e⟩ := converges syms (catalog r syms d)
  refine ⟨k,fun n le => ?_⟩
  rw [e n le]
  intro X P db dg sep small clear
  have eq := exact_run P h sep (finite r syms d P small) syms
  rw [Machine.run,(clear_iff P).mpr clear,Bool.true_and] at eq
  simp only [Reader.run,Reader.scan,stream,List.foldr_map]
  exact eq

/-- Any stage that answers every query already bounds the height of
    the schemes needed in the ordinary, expanded program signature. -/
theorem ceiling (n : Nat)
    (exactStage : (Machine.reader (stage syms (catalog r syms d) n)).Recognizes d) :
    HeightBound r d n := by
  classical
  intro X H P sep small q ok
  let table := stage syms (catalog r syms d) n
  have raw : HasPrefixAnswer P.univ P.premise P.conclusion := by
    rw [Restricted.Equivalence.raw syms (fun _ _ => False) (fun _ => True),
      ← Restricted.exists_iff]
    exact ⟨_,_,ok⟩
  have clear := clear_of_accept P ok
  have run := (exactStage P sep small clear).mpr raw
  have good : Machine.run table P = true := by
    rw [Machine.run,(clear_iff P).mpr clear,Bool.true_and]
    simp only [Reader.run,Reader.scan,stream,List.foldr_map] at run
    exact run
  obtain ⟨xs,h⟩ := Option.isSome_iff_exists.mp ((Machine.agrees table P).mp good)
  obtain ⟨_,mem,f⟩ := picked P h
  obtain ⟨valid,bound⟩ := invariant syms _ mem
  refine ⟨_,_,Packet.use P valid.1 sep clear f,fun x => ?_⟩
  rw [assemble,height_load]
  have le : cost (fetch P xs x) ≤ (xs.map cost).foldr max 0 :=
    le_max (List.mem_map.mpr ⟨_,(Packet.taken P f x).1,rfl⟩)
  exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans le
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_of_lt bound)))

end JCA.LocalSlots.Learn
