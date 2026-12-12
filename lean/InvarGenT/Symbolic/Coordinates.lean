import InvarGenT.Symbolic.Terms

namespace InvarGenT.Symbolic.SortModel
open Form
variable {M : SortModel}

/-- A fresh block beginning at k supplies one name per coordinate.
    Repeated uses of a coordinate may share a name. -/
def aliases (M : SortModel) (k : Name) (cs : List Nat) : Aliases M.language where
  names := cs.map (k + ·)
  pins := cs.map fun c => Test.eq (.var (k+c)) (.const c)
  coords w x := M.coord w (x-k)
  spec w ρ := by
    simp [atoms,Agree,language,Test.holds,Term.eval,Name,Nat.add_sub_cancel_left]

def Term.alias (k : Name) : Term M → Term M
  | .const c => .var (k+c)
  | .app f l r => .app f (l.alias k) (r.alias k)
  | t => t

@[simp] theorem Term.alias_stable (k : Name) (t : Term M) : (t.alias k).coords = [] := by
  induction t <;> simp_all [alias,coords]

theorem Term.alias_eval (k : Name) (t : Term M) (cs : List Nat)
    (covered : ∀ c ∈ t.coords, c ∈ cs)
    (fresh : ∀ x ∈ t.reads, x < k)
    (w : M.World) (ρ : Values M.language) :
    (t.alias k).eval w
      (write (aliases M k cs).names ρ ((aliases M k cs).coords w)) = t.eval w ρ := by
  induction t with
  | lit => rfl
  | const c =>
    have mem : k+c ∈ (aliases M k cs).names :=
      List.mem_map.mpr ⟨c,covered _ (.head _),rfl⟩
    rw [alias,eval,write_in _ _ mem]
    simp [aliases,eval,Name,Nat.add_sub_cancel_left]
  | var x =>
    have h := fresh x (.head _)
    have miss : x ∉ (aliases M k cs).names := by
      rintro m
      obtain ⟨c,_,eq⟩ := List.mem_map.mp m
      change k+c = x at eq
      exact Nat.not_lt.mpr (Nat.le_add_right k c) (eq.symm ▸ h)
    exact write_out _ _ miss
  | app f l r ih jh =>
    simp only [coords,reads,List.forall_mem_append] at covered fresh
    rw [alias,eval,eval,ih covered.1 fresh.1,jh covered.2 fresh.2]

theorem below {k x : Name} (cs : List Nat) (h : x < k) : x ∉ (aliases M k cs).names := by
  intro m
  obtain ⟨c,_,eq⟩ := List.mem_map.mp m
  change k+c = x at eq
  exact Nat.not_lt.mpr (Nat.le_add_right k c) (eq.symm ▸ h)

theorem copies {k x : Name} {t : Term M}
    (target : x < k) (fresh : ∀ y ∈ t.reads, y < k) :
    (aliases M k t.coords).Copies (binding x t) (binding x (t.alias k)) := by
  refine Aliases.copies_of_value _ rfl (below _ target) ?_
  exact t.alias_eval k _ (fun _ h => h) fresh

def aliasSubst (x : Name) (t : Term M) (k : Name) (p : Form M.language) :
    Option (Form M.language) :=
  (aliases M k t.coords).pin <$> (replace x (t.alias k)).apply p

theorem aliasSubst_iff {k x : Name} {t : Term M} {p q : Form M.language}
    (target : x < k) (fresh : ∀ y ∈ t.reads, y < k)
    (free : ∀ y ∈ p.free, y < k) (eq : aliasSubst x t k p = some q)
    (w : M.World) (ρ : Values M.language) :
    Holds w ρ q ↔ Holds w ((binding x t).put w ρ) p := by
  obtain ⟨u,ok,rfl⟩ := Option.map_eq_some.mp eq
  exact Aliases.under _ (copies target fresh) _ (fun _ m => below _ (free _ m)) ok w ρ

end InvarGenT.Symbolic.SortModel
