import InvarGenT.Shared.Safety
import «thesis-review-33»
import «thesis-review-35»
import «thesis-review-39»

namespace InvarGenT.Runtime.Shared
open AllRecursiveTypings

/-- Public coordinates are part of the result type. Only the integer
    field is observed. Each typing may use its own private witness. -/
structure Family (K W : Type) where
  tag : Nat
  code : K → List Int
  injective : ∀ {k j}, code k = code j → k = j
  post : K → Int → W → Prop

namespace Family
variable {K W : Type} (f : Family K W)

def ty (k) := Ty.data f.tag [] (f.code k)

def ctor : Ctor where
  arity := 1
  Public := K
  Hidden := Int × W
  guard k pair := f.post k pair.1 pair.2
  result := f.ty
  datatype _ := ⟨_,_,_,rfl⟩
  field _ pair _ := .int pair.1

def pat (x : Name) : Pat := .ctor f.ctor (fun _ => .bind x)

theorem fits (x k) : (f.pat x).Fits (f.ty k) :=
  .ctor (k := f.ctor) k (fun _ _ _ => .bind ..)

theorem ty_eq {a b} : f.ty a = f.ty b ↔ a = b :=
  ⟨fun h => f.injective (Ty.data.inj h).2.2,congrArg f.ty⟩

theorem binds (x k Δ) : (f.pat x).Binds (f.ty k) Δ ↔
    ∃ r w, f.post k r w ∧ Δ = [(x,.int r)] := by
  rw [← Pat.up_iff]
  simp only [pat,Pat.up,ctor,ty_eq]
  constructor
  · rintro ⟨_,⟨r,w⟩,fields,rfl,post,rfl,each⟩
    exact ⟨r,w,post,by simp [gather,each]⟩
  · rintro ⟨r,w,post,rfl⟩
    exact ⟨k,(r,w),fun _ => [(x,.int r)],rfl,post,rfl,fun _ => rfl⟩

theorem numeric (x k Δ) (h : (f.pat x).Binds (f.ty k) Δ) : Numeric Δ := by
  obtain ⟨r,_,_,rfl⟩ := (f.binds x k Δ).mp h
  intro entry m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨r,rfl⟩

variable {inv : Invariant} {c : Bool} {Γ : Env} {x : Name} {a e : Expr}
    {t : Ty} {allowed : K → Prop}

/-- The call must typecheck at every key admitted by `allowed`, an abstract
    key predicate supplied to the rule (not itself tied to a compiler scheme).
    The consumer sees exactly the intersection of the projections to the
    visible integer field. -/
theorem opening (sat : ∃ k, allowed k)
    (call : ∀ k, allowed k → Judgment inv .shared false Γ a (f.ty k))
    (consume : ∀ r, Common allowed f.post r →
      Judgment inv .shared c (Γ.extend [(x,.int r)]) e t) :
    Judgment inv .shared c Γ (.letIn (f.pat x) a e) t := by
  obtain ⟨b,h⟩ := sat
  refine .shared (I := Subtype allowed) ⟨b,h⟩ (fun k => f.ty k.val)
    (fun k => call _ k.property) (fun k => f.fits _ k.val) (fun k => f.numeric _ k.val) ?_
  intro Δ joint
  obtain ⟨r,_,_,rfl⟩ := (f.binds _ _ _).mp (joint ⟨b,h⟩)
  apply consume
  intro k hk
  obtain ⟨s,w,post,eq⟩ := (f.binds _ _ _).mp (joint ⟨k,hk⟩)
  obtain rfl : r = s := by simpa using eq
  exact ⟨w,post⟩

end Family
end InvarGenT.Runtime.Shared
