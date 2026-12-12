import InvarGenT.Progress.CompareCode

namespace InvarGenT.Progress.Automatic
open Screen Indexed Inventory

theorem number_self (n : Number) : code n.erase n.erase := by
  induction n with
  | lit | ref => simp [Number.erase,code]
  | add _ _ l r => simp [Number.erase,code,l,r]
  | scale _ _ ih => simp [Number.erase,code,ih]

theorem code_self (e : Code) : code e.erase e.erase := by
  induction e with
  | var | reject => simp [Code.erase,code]
  | number n => exact number_self n
  | construct _ _ _ ih => simpa [Code.erase,code,every_iff] using ih
  | app _ _ _ l r => simp [Code.erase,code,l,r]
  | abs _ _ _ _ ih =>
    simp [Code.erase,code,every_iff,pat_self,number_self,ih]
    exact fun _ _ => ⟨number_self _,number_self _⟩
  | assertLe _ _ _ ih => simp [Code.erase,code,number_self,ih]
  | assertEq _ _ _ _ a b c => simp [Code.erase,code,a,b,c]
  | openAt _ _ _ _ l r | letIn _ _ _ _ l r => simp [Code.erase,code,pat_self,l,r]
  | supply _ _ _ ih | hide _ _ ih => exact ih

def matchesKey : Entry → Entry → Bool
  | .block a,.block b => a.arity == b.arity
  | .fn a,.fn b => code a b
  | _,_ => false

def identity (x : Entry) := matchesKey x x = true

theorem pattern_self (p : Pat) : ∀ x ∈ pattern p, identity x := by
  induction p with
  | wild | bind => simp [pattern]
  | both _ _ l r => rw [pattern,List.forall_mem_append]; exact ⟨l,r⟩
  | ctor _ _ ih =>
    rw [pattern,List.forall_mem_cons,Inventory.each_iff]
    exact ⟨by simp [identity,matchesKey],ih⟩

theorem inner_self {e} (h : code e e) : ∀ x ∈ expr e, identity x := by
  induction e with
  | var | lit | reject => simp [expr]
  | add _ _ l r | app _ _ l r =>
    rw [expr,List.forall_mem_append]
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    exact ⟨l a,r b⟩
  | scale _ _ ih => exact ih ((Bool.and_eq_true ..).mp h).2
  | ctor _ _ ih =>
    rw [expr,List.forall_mem_cons,Inventory.each_iff]
    simp [code,every_iff] at h
    exact ⟨by simp [identity,matchesKey],fun i => ih i (h i)⟩
  | abs _ _ _ _ _ il ir ie =>
    simp only [expr,List.forall_mem_cons,List.forall_mem_append,Inventory.each_iff]
    refine ⟨h,fun i => ?_⟩
    simp [code,every_iff,pat_self] at h
    exact ⟨⟨⟨pattern_self _,fun j => il i j ((h i).2 j).1⟩,
      fun j => ir i j ((h i).2 j).2⟩,ie i (h i).1⟩
  | assertLe _ _ _ a b c | assertEq _ _ _ a b c =>
    simp only [expr,List.forall_mem_append]
    simp only [code,Bool.and_eq_true] at h
    exact ⟨⟨a h.1.1,b h.1.2⟩,c h.2⟩
  | letIn _ _ _ a b =>
    simp only [expr,List.forall_mem_append]
    simp only [code,Bool.and_eq_true] at h
    exact ⟨⟨pattern_self _,a h.1.2⟩,b h.2⟩
  | letRec => contradiction

theorem linked_self (ds : List Definition) (e : Code) :
    ∀ x ∈ expr (link ds e), identity x := by
  induction ds with
  | nil => exact inner_self (code_self e)
  | cons d ds ih =>
    rw [link,expr,List.forall_mem_append]
    exact ⟨inner_self (code_self d.body),ih⟩

theorem names_self (j : Job) : ∀ x ∈ names j, identity x := by
  rw [names,List.forall_mem_append]
  refine ⟨linked_self _ _,fun _ h => ?_⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  simp [identity,matchesKey]

end InvarGenT.Progress.Automatic
