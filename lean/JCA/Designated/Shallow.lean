import JCA.Designated.Plan
import JCA.Decision.Enumerate

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {U K T : Mask n} {order : Comparison n} {mode : Rule}
  {pub : Comparison n} {priv : Mask n} [DecidablePred T]
  {E D C : System rank n} (W : Written D C)

theorem accepts_written {η : Inputs rank n} {P : Plan η}
    (fixed : ∀ t ∈ W.nodes, P.project t = t) {F : System rank n}
    (part : Contains W.nodes F) (θ : Inputs rank n) : P.accepts θ F ↔ Holds F θ := by
  simp only [Plan.accepts,Holds]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro m
  rw [fixed _ (part _ m).1,fixed _ (part _ m).2]

def Bounded (k : Nat) (E : System rank n) :=
  E.length ≤ n ∧ ∀ t ∈ sides E, Decision.Within k t

theorem compress (A : Alphabet rank) {η : Inputs rank n} (γ : Inputs rank n)
    (small : E.length ≤ n) (esc : Escape U K order mode (embed E))
    (h : Holds E η) (d : Holds D η) (rel : ∀ t, Holds E t → Holds D t → Holds C t) :
    ∃ P : Plan η, (∀ i, γ i ∈ P.marks) ∧
      (∀ v, (P.choices v).length ≤ width n) ∧
      P.marks.length ≤ n+n + (n+n) + W.nodes.length ∧
      Bounded (limit n W.nodes.length) (project P E) ∧
      Escape U K order mode (embed (project P E)) ∧
      Holds (project P E) P.witness ∧ Holds D P.witness ∧
      Shallow (project P E ++ D) P.witness (limit n W.nodes.length) ∧
      ∀ t, Holds (project P E) t → Holds D t → Holds C t := by
  have active : Holds (E ++ D) η :=
    fun e m => (List.mem_append.mp m).elim (h e) (d e)
  have imp (θ) (both : Holds (E ++ D) θ) : Holds C θ :=
    rel θ (fun e m => both e (List.mem_append_left _ m))
      (fun e m => both e (List.mem_append_right _ m))
  obtain ⟨P,extra,bound,length,full,depth,nodes,fixed,replay⟩ := marked_plan W A γ small active
  have pre := accepts_written W fixed W.premise
  have post := accepts_written W fixed W.goal
  refine ⟨P,extra,bound,length,⟨?_,?_⟩,project_escape P A h full esc,
    (project_holds ..).mpr (P.consistency h),(pre _).mp (P.consistency d),?_,?_⟩
  · simpa only [project,List.length_map] using small
  · have eq : sides (project P E) = (sides E).map P.project := by
      simp only [sides,project,List.map_append,List.map_map]
      rfl
    rw [eq,List.forall_mem_map]
    exact fun t m => Decision.within_eval (depth t m)
  · intro e m
    rcases List.mem_append.mp m with hit | mem
    · obtain ⟨f,mf,rfl⟩ := List.mem_map.mp hit
      exact depth _ (in_sides mf).1
    · have marked := (W.premise _ mem).1
      have le := nodes _ marked
      rwa [fixed _ marked] at le
  · intro θ e f
    have a := (project_holds ..).mp e
    have b := (pre _).mpr f
    exact (post _).mp (replay imp θ (fun i m => (List.mem_append.mp m).elim (a i) (b i)))

theorem shorten_answer (A : Alphabet rank) (closed : PublicClosed U T pub)
    (small : E.length ≤ n) (ok : Single U K order T mode D C pub priv E) :
    ∃ F, Bounded (limit n W.nodes.length) F ∧ Single U K order T mode D C pub priv F := by
  obtain ⟨esc,valid,⟨η,h,d⟩,rel⟩ := single_iff.mp ok
  obtain ⟨P,_,_,_,size,kept,hit,pre,_,post⟩ := compress W A η small esc h d rel
  exact ⟨_,size,single_iff.mpr ⟨kept,(public_iff U T pub priv A closed _).mpr
    (project_wins P A h ((public_iff U T pub priv A closed _).mp valid)),⟨_,hit,pre⟩,post⟩⟩

/-- A single depth bound for arbitrary weak presentations, idempotent
    strong presentations, and their intersection. The prefix comparison
    in the escape test need not agree with the read policy. -/
theorem shallow_iff (A : Alphabet rank) (closed : PublicClosed U T pub) :
    HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv ↔
      ∃ E, Bounded (limit n W.nodes.length) E ∧ Single U K order T mode D C pub priv E := by
  rw [core]
  exact ⟨fun ⟨_,small,h⟩ => shorten_answer W A closed small h,
    fun ⟨E,b,h⟩ => ⟨E,b.1,h⟩⟩

end JCA.Designated
