import InvarGenT.Indexed.Facts

namespace InvarGenT.Indexed
open Symbolic SortModel

/-- An integer parameter chosen from the surrounding types before
    generating the call and opening the package. -/
structure Key where
  lhs : Num
  rhs : Num
  yes : Num
  no : Num

namespace Key
variable (k : Key)

def reads := k.lhs.reads ++ k.rhs.reads ++ k.yes.reads ++ k.no.reads
def allowedBy (scope : List Name) := k.reads.all (scope.contains ·)
def value (ρ : Val) := if val ρ k.lhs < val ρ k.rhs then val ρ k.yes else val ρ k.no

theorem depends {scope : List Name} (allowed : k.allowedBy scope) (ρ τ : Val)
    (agree : ∀ y ∈ scope, ρ y = τ y) : k.value ρ = k.value τ := by
  have all : ∀ y ∈ k.reads, ρ y = τ y :=
    fun y m => agree y (by simpa using List.all_eq_true.mp allowed y m)
  simp only [reads,List.forall_mem_append] at all
  have eq (t : Num) (ok : ∀ y ∈ t.reads, ρ y = τ y) : val ρ t = val τ t :=
    Term.local_eval (M := integers) () _ _ _ ok
  rw [value,value,eq _ all.1.1.1,eq _ all.1.1.2,eq _ all.1.2,eq _ all.2]

def pin (x : Name) (t : Num) (body : F) : F :=
  .all [x] (.imp [.eq (.var x) t] body)

theorem pin_iff (x : Name) (t : Num) (body : F) (ρ : Val) (fresh : x ∉ t.reads) :
    valid ρ (pin x t body) ↔ valid (update [x] ρ (fun _ => val ρ t)) body := by
  have pinned := (binding x t).pinned fresh body () ρ
  unfold valid update
  rw [write_cons,write_nil]
  exact pinned

/-- Strict comparison over mathematical integers. The second case
    includes equality. -/
def casesAt (x : Name) (body : F) : F :=
  .and (.imp [.le (.app Op.add k.lhs (.lit (1 : Int))) k.rhs] (pin x k.yes body))
       (.imp [.le k.rhs k.lhs] (pin x k.no body))

theorem cases_iff (ρ : Val) (x : Name) (body : F) (fresh : x ∉ k.reads) :
    valid ρ (k.casesAt x body) ↔ valid (update [x] ρ (fun _ => k.value ρ)) body := by
  have l : x ∉ k.yes.reads := fun h => fresh (List.mem_append_left _ (List.mem_append_right _ h))
  have r : x ∉ k.no.reads := fun h => fresh (List.mem_append_right _ h)
  have single (a : Atom) (q : F) : valid ρ (.imp [a] q) ↔ (holds ρ a → valid ρ q) :=
    by simp [valid,atoms,holds]; rfl
  change (valid ρ (.imp _ _) ∧ valid ρ (.imp _ _)) ↔ _
  rw [single,single,pin_iff x _ _ _ l,pin_iff x _ _ _ r]
  change ((val ρ k.lhs + 1 ≤ val ρ k.rhs → _) ∧ (val ρ k.rhs ≤ val ρ k.lhs → _)) ↔ _
  unfold value
  by_cases lt : val ρ k.lhs < val ρ k.rhs
  · simp [lt,show val ρ k.lhs + 1 ≤ val ρ k.rhs by omega,
      show ¬val ρ k.rhs ≤ val ρ k.lhs by omega]
  · simp [lt,show ¬val ρ k.lhs + 1 ≤ val ρ k.rhs by omega,
      show val ρ k.rhs ≤ val ρ k.lhs by omega]

def choose (x : Name) (Γ : Locals) (t : TypeExpr) (body : F) : F :=
  if clear [x] Γ t && k.allowedBy (localNames Γ ++ t.reads) then k.casesAt x body
  else impossible

theorem chooses {x Γ t body ρ} (ok : valid ρ (k.choose x Γ t body)) :
    clear [x] Γ t ∧ valid (update [x] ρ (fun _ => k.value ρ)) body := by
  unfold choose at ok
  split at ok
  · rename_i test
    obtain ⟨c,s⟩ := (Bool.and_eq_true ..).mp test
    have fresh : x ∉ k.reads := by
      intro m
      have y : x ∈ localNames Γ ++ t.reads := by simpa using List.all_eq_true.mp s _ m
      simpa using List.all_eq_true.mp c _ y
    exact ⟨c,(k.cases_iff _ _ _ fresh).mp ok⟩
  · exact (absurdity _ ok).elim

end Key
end InvarGenT.Indexed
