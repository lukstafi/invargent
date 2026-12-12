import InvarGenT.Pattern

namespace InvarGenT.Symbolic

/-- A variable name fixes its sort. A world supplies the interpretation
    of declared constants. SatEx may choose a fresh world, while ordinary
    quantifiers range over values in the current one. -/
structure Language where
  Val : Name → Type
  base : ∀ x, Val x
  World : Type
  Atom : Type
  reads : Atom → List Name
  holds : World → (∀ x, Val x) → Atom → Prop
  local_atom : ∀ w ρ τ a, (∀ x ∈ reads a, ρ x = τ x) → (holds w ρ a ↔ holds w τ a)

abbrev Values (L : Language) := ∀ x, L.Val x
variable {L : Language}

def write (xs : List Name) (ρ τ : Values L) : Values L :=
  fun x => if x ∈ xs then τ x else ρ x

@[simp] theorem write_in {x : Name} {xs : List Name} (ρ τ : Values L)
    (h : x ∈ xs) : write xs ρ τ x = τ x := if_pos h

@[simp] theorem write_out {x : Name} {xs : List Name} (ρ τ : Values L)
    (h : x ∉ xs) : write xs ρ τ x = ρ x := if_neg h

@[simp] theorem write_id (xs : List Name) (ρ : Values L) : write xs ρ ρ = ρ := by
  funext x; simp [write]

def Outside (xs : List Name) (ρ τ : Values L) := ∀ x, x ∉ xs → τ x = ρ x

theorem write_outside (xs : List Name) (ρ τ : Values L) : Outside xs ρ (write xs ρ τ) :=
  fun _ h => write_out _ _ h

theorem Outside.restore {xs : List Name} {ρ τ : Values L} (h : Outside xs ρ τ) :
    write xs ρ τ = τ := by
  funext x
  by_cases mem : x ∈ xs
  · exact write_in _ _ mem
  · exact (write_out _ _ mem).trans (h _ mem).symm

inductive Form (L : Language) where
  | atom (a : L.Atom)
  | top
  | and (p q : Form L)
  | imp (ps : List L.Atom) (q : Form L)
  | all (xs : List Name) (p : Form L)
  | ex (xs : List Name) (p : Form L)
  | satEx (xs : List Name) (p : Form L)

def Agree (xs : List Name) (ρ τ : Values L) := ∀ x ∈ xs, ρ x = τ x

def atoms (w : L.World) (ρ : Values L) (as : List L.Atom) :=
  ∀ a ∈ as, L.holds w ρ a

def remove (bound xs : List Name) := xs.filter (fun x => !bound.contains x)

@[simp] theorem mem_remove {x : Name} {bound xs : List Name} :
    x ∈ remove bound xs ↔ x ∈ xs ∧ x ∉ bound := by simp [remove]

theorem Agree.under {xs ys : List Name} {ρ τ : Values L} (h : Agree (remove xs ys) ρ τ)
    (σ : Values L) : Agree ys (write xs ρ σ) (write xs τ σ) := by
  intro x mem
  by_cases b : x ∈ xs
  · rw [write_in _ _ b,write_in _ _ b]
  · rw [write_out _ _ b,write_out _ _ b,h _ (mem_remove.mpr ⟨mem,b⟩)]

theorem agree_atoms (w : L.World) {ρ τ : Values L} {as : List L.Atom}
    (h : Agree (as.flatMap L.reads) ρ τ) : atoms w ρ as ↔ atoms w τ as := by
  have eq (a : L.Atom) (ma : a ∈ as) :=
    L.local_atom w ρ τ a (fun x hx => h x (List.mem_flatMap.mpr ⟨a,ma,hx⟩))
  exact ⟨fun p a m => (eq a m).mp (p a m),fun p a m => (eq a m).mpr (p a m)⟩

namespace Form

def free : Form L → List Name
  | .top => []
  | .atom a => L.reads a
  | .and p q => p.free ++ q.free
  | .imp ps q => ps.flatMap L.reads ++ q.free
  | .all xs p | .ex xs p | .satEx xs p => remove xs p.free

/-- Translate named binders to the interpreted formula language used
    by the expression checker. -/
def interpret (w : L.World) (ρ : Values L) : Form L → Formula
  | .top => .atom True
  | .atom a => .atom (L.holds w ρ a)
  | .and p q => .both (p.interpret w ρ) (q.interpret w ρ)
  | .imp ps q => .imp (atoms w ρ ps) (q.interpret w ρ)
  | .all xs p => .all fun τ => p.interpret w (write xs ρ τ)
  | .ex xs p => .ex fun τ => p.interpret w (write xs ρ τ)
  | .satEx xs p => .ex fun v => .ex fun τ => p.interpret v (write xs ρ τ)

def Holds (w : L.World) (ρ : Values L) (p : Form L) := (p.interpret w ρ).Holds

variable (w : L.World) (ρ : Values L)

@[simp] theorem holds_top : Holds w ρ .top := trivial

@[simp] theorem holds_atom (a : L.Atom) : Holds w ρ (.atom a) ↔ L.holds w ρ a := Iff.rfl

@[simp] theorem holds_and (p q : Form L) :
    Holds w ρ (.and p q) ↔ Holds w ρ p ∧ Holds w ρ q := Iff.rfl

@[simp] theorem holds_imp (ps : List L.Atom) (q : Form L) :
    Holds w ρ (.imp ps q) ↔ (atoms w ρ ps → Holds w ρ q) := Iff.rfl

@[simp] theorem holds_all (xs : List Name) (p : Form L) :
    Holds w ρ (.all xs p) ↔ ∀ τ, Holds w (write xs ρ τ) p := Iff.rfl

@[simp] theorem holds_ex (xs : List Name) (p : Form L) :
    Holds w ρ (.ex xs p) ↔ ∃ τ, Holds w (write xs ρ τ) p := Iff.rfl

@[simp] theorem holds_satEx (xs : List Name) (p : Form L) :
    Holds w ρ (.satEx xs p) ↔ ∃ v τ, Holds v (write xs ρ τ) p := Iff.rfl

theorem agree {ρ τ : Values L} (p : Form L) (h : Agree p.free ρ τ) :
    Holds w ρ p ↔ Holds w τ p := by
  induction p generalizing w ρ τ with
  | top => simp
  | atom a => exact L.local_atom w ρ τ a h
  | and p q ih jh =>
    exact and_congr (ih w (fun i m => h i (List.mem_append_left _ m)))
      (jh w (fun i m => h i (List.mem_append_right _ m)))
  | imp ps q ih =>
    exact imp_congr (agree_atoms w (fun i m => h i (List.mem_append_left _ m)))
      (ih w (fun i m => h i (List.mem_append_right _ m)))
  | all xs p ih => exact forall_congr' (fun σ => ih w (Agree.under h σ))
  | ex xs p ih => exact exists_congr (fun σ => ih w (Agree.under h σ))
  | satEx xs p ih => exact exists_congr fun v => exists_congr fun σ => ih v (Agree.under h σ)

def conj : List (Form L) → Form L
  | [] => .top
  | f :: fs => .and f (conj fs)

@[simp] theorem holds_conj (fs : List (Form L)) :
    Holds w ρ (conj fs) ↔ ∀ f ∈ fs, Holds w ρ f := by
  induction fs <;> simp_all [conj]

@[simp] theorem free_conj (fs : List (Form L)) : (conj fs).free = fs.flatMap free := by
  induction fs <;> simp_all [conj,free]

end Form
end InvarGenT.Symbolic
