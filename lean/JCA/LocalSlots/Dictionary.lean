import JCA.LocalSlots.Subsets
import JCA.LocalSlots.Ceilings

namespace JCA.LocalSlots.Compile
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {d : Nat}
    {ps : List (Profile r)} {words : List (Pattern (wire r) Nat)}
    {xs ys : Packet r}

variable (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def bundle (w : X → Pattern (wire r) Nat) : Packet r :=
  P.xs.items.map (fun x => (profile P x,w x))

theorem portable (sep : Restricted.NoCross P)
    {w : X → Pattern (wire r) Nat} (ok : Restricted.Accept P (fun x => (load P).term (w x))) :
    Packet.Valid (bundle P w) := by
  apply Packet.back P
  intro i
  constructor
  · obtain ⟨g,⟨θ,e⟩,b,h⟩ := (ok i).1
    refine ⟨θ,fun x m => ?_⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact (Packet.before_iff P (x := (profile P j,w j)) rfl i _).mpr ⟨b,(e _).symm.trans (h _)⟩
  · intro θ h x m
    have before j := (Packet.before_iff P (x := (profile P j,w j)) rfl i _).mp
      (h _ (List.mem_map.mpr ⟨j,P.xs.complete _,rfl⟩))
    obtain ⟨b,e⟩ := (open_iff P P sep i _).mp before
    obtain ⟨c,f⟩ := (ok i).2 _ ⟨θ,fun _ => rfl⟩ b (funext e)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    refine (Packet.after_iff P (x := (profile P j,w j)) rfl i _).mpr ⟨c,?_⟩
    unfold Restricted.use at f
    rw [after_eval,← show b = _ from funext f]
    exact e j

attribute [local instance] Decision.termEq
variable [DecidableEq S]

theorem complete (clear : Clear P) (allow : Learn.Allowed P ps)
    {w : X → Pattern (wire r) Nat} (mem : ∀ x, w x ∈ words)
    (ok : Packet.Valid (bundle P w)) :
    (pick P (table ps words)).isSome = true := by
  have h : ∀ x ∈ bundle P w, x.1 ∈ ps ∧ x.2 ∈ words := by
    intro x m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact ⟨allow j,mem j⟩
  obtain ⟨ys,m,rel⟩ := covers h ok
  refine (present P).mpr ⟨clear,ys,m,(fits_iff ..).mpr fun i => ?_⟩
  have hi := rel i
  simp only [bundle,count,fiber,List.filter_map,List.length_map,Function.comp_def] at hi
  exact hi

variable (syms : Roster S)

include syms in
theorem exact_of_dictionary (D : Dictionary r d words) (sep : Restricted.NoCross P)
    (ht : Restricted.Bounded P d) (allow : Learn.Allowed P ps) :
    Machine.run (table ps words) P = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion := by
  refine ⟨Learn.run_sound P (fun _ => sound) sep syms,?_⟩
  rw [Machine.agrees,Restricted.Equivalence.raw syms (fun _ _ => False) (fun _ => True),
    ← Restricted.exists_iff]
  rintro ⟨_,q,ok⟩
  obtain ⟨w,m,h⟩ := D P sep ht q ok
  exact complete P (clear_of_accept P ok) allow m (portable P sep h)

theorem exact_linear (lin : Restricted.Independent P) (ht : Restricted.Bounded P d)
    (allow : Learn.Allowed P ps) :
    Machine.run (table ps (Linear.words r syms d)) P = true ↔
      HasPrefixAnswer P.univ P.premise P.conclusion := by
  have sep := Restricted.independent_apart P lin
  refine ⟨Learn.run_sound P (fun _ => sound) sep syms,?_⟩
  rw [Machine.agrees,Restricted.Equivalence.raw syms (fun _ _ => False) (fun _ => True),
    ← Restricted.exists_iff]
  rintro ⟨_,q,ok⟩
  obtain ⟨p,h,m⟩ := Linear.compact P syms lin ht ok
  exact complete P (clear_of_accept P ok) allow m (Packet.valid P sep h)

theorem recognizes (r : S → Nat) (syms : Roster S) (d : Nat) :
    Linear.Recognizes (Machine.reader (table (catalog r syms d) (Linear.words r syms d))) d := by
  intro X P db dg lin ht clear
  have eq := exact_linear P syms lin ht (finite r syms d P ht)
  rw [Machine.run,(clear_iff P).mpr clear,Bool.true_and] at eq
  simp only [Reader.run,Reader.scan,stream,List.foldr_map]
  exact eq

end JCA.LocalSlots.Compile
