import JCA.Designated.Inputs
import JCA.Certificate.Pool

namespace JCA.Designated.Family
open Pattern Certificate

variable {S I B : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T]
    (mode : Rule) (D C : I → System rank n) (pub : Comparison n) (priv : Mask n)

def Shared (D C : I → System rank n) (R : Relation rank (Fin n)) :=
  (∃ g, R g ∧ ∀ i, Holds (D i) g) ∧ ∀ i t, R t → Holds (D i) t → Holds (C i) t

def Common :=
  ∃ (B : Type) (E : Matrix rank n B), Escape U K order mode E ∧
    Leading U T (reads pub priv) E ∧ Shared D C (projects E)

def Good (E : System rank n) :=
  Escape U K order mode (embed E) ∧ Leading U T (reads pub priv) (embed E) ∧ Shared D C (Holds E)

variable {U K order T mode D C pub priv}

omit [DecidablePred T] in
theorem ordinary {R : Relation rank (Fin n)} (ok : Shared D C R) : Answers D C R := by
  obtain ⟨⟨g,h,d⟩,r⟩ := ok
  exact fun i => ⟨⟨g,h,d i⟩,r i⟩

theorem common_lead (h : Common U K order T mode D C pub priv) :
    HasLead U K order T mode D C pub priv := by
  obtain ⟨B,E,s,v,a⟩ := h
  exact ⟨B,E,s,v,ordinary a⟩

theorem compatible (A : Alphabet rank) (inputs : ∀ i, InputOnly (retained U T) (D i))
    (together : ∃ g, ∀ i, Holds (D i) g) :
    HasLead U K order T mode D C pub priv ↔ Common U K order T mode D C pub priv := by
  refine ⟨?_,common_lead⟩
  rintro ⟨B,E,esc,v,w⟩
  obtain ⟨g,hit⟩ := together
  obtain ⟨play,legal,win⟩ := (trailing_iff U T E A.base).mp (leading_trailing A v)
  exact ⟨B,E,esc,v,⟨play g,win g,fun i => input_substitution (inputs i)
    (fun j s => (legal.1 j s g).symm) (hit i)⟩,fun i => (w i).2⟩

theorem ground_exists {E : Matrix rank n B} (esc : Escape U K order mode E)
    (v : Leading U T (reads pub priv) E) (a : Shared D C (projects E))
    (heads : mode ≠ .weak → PublicHeads E) :
    ∃ F : System rank n, Good U K order T mode D C pub priv F := by
  obtain ⟨⟨g,⟨β,h⟩,d⟩,r⟩ := a
  let F := ground β E
  refine ⟨strip F,?_⟩
  have eq : Holds (strip F) = projects F := by rw [← embed_projects,embed_strip]
  rw [Good,eq,embed_strip]
  refine ⟨(grounding β E).escape heads esc,ground_leading β E v,
    ⟨_,⟨Empty.elim,(ground_holds β E _ _).mpr h⟩,d⟩,?_⟩
  rintro i t ⟨b,w⟩
  exact r i t ⟨β,(ground_holds β E _ b).mp w⟩

theorem common_core : Common U K order T mode D C pub priv ↔
    ∃ E, E.length ≤ n ∧ Good U K order T mode D C pub priv E := by
  constructor
  · rintro ⟨B,E,s,v,a⟩
    have existsF : ∃ F, Good U K order T mode D C pub priv F := by
      by_cases weak : mode = .weak
      · exact ground_exists s v a (fun ne => (ne weak).elim)
      have solved : Solved E := by
        cases mode with
        | weak => exact (weak rfl).elim
        | strong => exact s.1
        | both => exact s.2.1
      have sub : (E.filter publicHead).Sublist E := List.filter_sublist
      exact ground_exists (escape_sublist sub s) (leading_sublist sub v)
        (by rwa [delete_private solved])
        (fun _ e m => (publicHead_iff _).mp (List.mem_filter.mp m).2)
    obtain ⟨F,e,ok,⟨t,h,d⟩,r⟩ := existsF
    obtain ⟨_,run,len⟩ := guided_fin h
    obtain ⟨G,sub,bound,enough⟩ := core_run run
    exact ⟨G,Nat.le_trans bound len,escape_sublist (sub.map _) e,leading_sublist (sub.map _) ok,
      ⟨t,fun _ m => h _ (sub.subset m),d⟩,fun i θ hit => r i θ (enough θ hit)⟩
  · exact fun ⟨E,_,s,v,a⟩ => ⟨Empty,embed E,s,v,by rwa [embed_projects]⟩

end JCA.Designated.Family
