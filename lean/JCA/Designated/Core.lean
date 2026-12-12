import JCA.Designated.Public

namespace JCA.Designated
open Pattern Certificate

variable {S X : Type} {rank : S → Nat} {n : Nat}

private theorem insert_sublist {xs ys : List X} (sub : xs.Sublist ys) {a : X} (h : a ∈ ys) :
    ∃ zs, zs.Sublist ys ∧ a ∈ zs ∧ xs ⊆ zs ∧ zs.length ≤ xs.length+1 := by
  induction sub with
  | slnil => contradiction
  | @cons x xs ys sub ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact ⟨_,sub.cons₂ _,.head _,fun _ m => .tail _ m,Nat.le_refl _⟩
    · obtain ⟨zs,s,m,k,b⟩ := ih hx
      exact ⟨zs,s.cons _,m,k,b⟩
  | @cons₂ x xs ys sub ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact ⟨_,sub.cons₂ _,.head _,fun _ m => m,Nat.le_succ _⟩
    · obtain ⟨zs,s,m,k,b⟩ := ih hx
      exact ⟨_,s.cons₂ _,.tail _ m,List.cons_subset_cons _ k,Nat.succ_le_succ b⟩

/-- Keep a parent atom for each pivot. This preserves the entire
    ground solution set and does not split, orient, or pad the atoms. -/
theorem core_run {E : Constraint rank X} {ps} (r : Run E ps) :
    ∃ F, F.Sublist E ∧ F.length ≤ ps.length ∧ ∀ t, Holds F t → Holds E t := by
  induction r with
  | done identity =>
    exact ⟨[],List.nil_sublist _,Nat.le_refl _,fun _ _ e m => congrArg _ (identity e m)⟩
  | @step E a ps found _ ih =>
    obtain ⟨F,sub,bound,entails⟩ := ih
    obtain ⟨G,s,rfl⟩ := List.sublist_map_iff.mp sub
    obtain ⟨e,m,w⟩ := found
    obtain ⟨H,small,hit,inc,short⟩ := insert_sublist s m
    rw [List.length_map] at bound
    refine ⟨H,small,Nat.le_trans short (Nat.succ_le_succ bound),?_⟩
    intro t ok
    have fixed := Pivot.preserves (a := a) ⟨e,hit,w⟩ ok
    have h : Holds (G.map (Eqn.map a.bind)) t := by
      rw [holds_map,fixed]
      exact fun f mf => ok f (inc mf)
    have yes := entails t h
    rwa [holds_map,fixed] at yes

variable {U K T : Mask n} {order : Comparison n} {mode : Rule}
  {pub : Comparison n} {priv : Mask n} [DecidablePred T]
  {D C : System rank n}

def Single (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T]
    (mode : Rule) (D C : System rank n) (pub : Comparison n) (priv : Mask n)
    (E : System rank n) :=
  LeadAnswer U K order T mode (fun _ : Unit => D) (fun _ => C) (reads pub priv) (embed E)

theorem single_iff {E : System rank n} :
    Single U K order T mode D C pub priv E ↔
      Escape U K order mode (embed E) ∧ Leading U T (reads pub priv) (embed E) ∧
      (∃ t, Holds E t ∧ Holds D t) ∧ (∀ t, Holds E t → Holds D t → Holds C t) := by
  simp [Single,LeadAnswer,Answers]

theorem core :
    HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv ↔
    ∃ E : System rank n, E.length ≤ n ∧ Single U K order T mode D C pub priv E := by
  rw [no_private]
  constructor
  · rintro ⟨F,h⟩
    have s : Single U K order T mode D C pub priv (strip F) := by
      rwa [Single,embed_strip]
    obtain ⟨a,v,⟨t,e,d⟩,r⟩ := single_iff.mp s
    obtain ⟨_,run,len⟩ := guided_fin e
    obtain ⟨G,sub,short,enough⟩ := core_run run
    refine ⟨G,Nat.le_trans short len,single_iff.mpr ⟨escape_sublist (sub.map _) a,
      leading_sublist (sub.map _) v,⟨t,fun f m => e f (sub.subset m),d⟩,?_⟩⟩
    exact fun u active => r u (enough u active)
  · exact fun ⟨E,_,ok⟩ => ⟨_,ok⟩

end JCA.Designated
