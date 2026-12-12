import InvarGenT.Indexed.Environment

namespace InvarGenT.Indexed
open Symbolic SortModel

/-- The result's integer index is public. Constructor-local indices
    determine the fields and constrain that public index. -/
structure Decl where
  tag : Nat
  result : Num
  guard : List Atom
  arity : Nat
  field : Fin arity → TypeExpr

namespace Decl
variable (d : Decl)

def ctor : Ctor where
  arity := d.arity
  Public := Int
  Hidden := Val
  result n := .data d.tag [] [n]
  datatype _ := ⟨_,_,_,rfl⟩
  field _ τ i := (d.field i).eval τ
  guard n τ := val τ d.result = n ∧ allHold τ d.guard

def pattern (ys : Fin d.arity → Name) : Pat := .ctor d.ctor fun i => .bind (ys i)

def bind (ys : Fin d.arity → Name) : Locals :=
  List.ofFn fun i => (ys i,d.field i)

def names :=
  d.result.reads ++ mentioned d.guard ++ (List.ofFn d.field).flatMap TypeExpr.reads

theorem within (ρ τ : Val) :
    val (update d.names ρ τ) d.result = val τ d.result ∧
    (allHold (update d.names ρ τ) d.guard ↔ allHold τ d.guard) ∧
    ∀ i, (d.field i).eval (update d.names ρ τ) = (d.field i).eval τ := by
  refine ⟨Term.local_eval (M := integers) () _ _ _ ?_,terms_agree _ ?_,
    fun i => TypeExpr.agree _ ?_⟩
  · exact fun y m => write_in _ _ (List.mem_append_left _ (List.mem_append_left _ m))
  · exact fun y m => write_in _ _ (List.mem_append_left _ (List.mem_append_right _ m))
  · exact fun y m => write_in _ _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,m⟩))

theorem fits (ys : Fin d.arity → Name) (n : Int) :
    Pat.Fits (d.pattern ys) (.data d.tag [] [n]) :=
  .ctor (k := d.ctor) n (fun _ _ _ => .bind ..)

theorem map_fn {α β : Type} {n : Nat} (g : α → β) (f : Fin n → α) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  apply List.ext_getElem <;> simp

theorem read_fields (ys : Fin d.arity → Name) (ρ : Val) :
    ground ρ (d.bind ys) = gather (fun i => [(ys i,(d.field i).eval ρ)]) := by
  have single {α : Type} (xs : List α) : (xs.map fun x => [x]).flatten = xs := by
    induction xs <;> simp_all
  unfold gather ground bind
  rw [map_fn]
  rw [← single (List.ofFn (fun i => (ys i,(d.field i).eval ρ))),map_fn]

theorem fields_unique (ys : Fin d.arity → Name) (n : Int) (τ : Val)
    {bs : Fin d.arity → Bindings}
    (ok : ∀ i, Pat.Binds (.bind (ys i)) (d.ctor.field n τ i) (bs i)) :
    gather bs = ground τ (d.bind ys) := by
  rw [d.read_fields]
  congr 1
  funext i
  have h := ok i
  generalize bs i = b at h ⊢
  cases h
  rfl

theorem bindings (ys : Fin d.arity → Name) {n : Int} {Δ : Bindings} :
    Pat.Binds (d.pattern ys) (.data d.tag [] [n]) Δ ↔
      ∃ τ : Val, val τ d.result = n ∧ allHold τ d.guard ∧ ground τ (d.bind ys) = Δ := by
  constructor
  · intro ok
    cases ok with
    | ctor a τ fields guard matches' =>
      exact ⟨τ,guard.1,guard.2,(d.fields_unique ys _ τ matches').symm⟩
  · rintro ⟨τ,eq,guard,rfl⟩
    rw [d.read_fields]
    exact .ctor (k := d.ctor) n τ _ ⟨eq,guard⟩ (fun i => .bind ..)

theorem transport (ys : Fin d.arity → Name) (ρ τ : Val) :
    ground (update d.names ρ τ) (d.bind ys) = ground τ (d.bind ys) := by
  rw [d.read_fields,d.read_fields]
  simp only [(d.within ρ τ).2.2]

end Decl
end InvarGenT.Indexed
