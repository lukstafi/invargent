import JCA.Monadic.Leaves

namespace JCA.Monadic
open Words

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (symbols : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def assignments : List (Tips rank n) :=
  (Decision.tuples n (fun _ => leaves rank symbols n)).filter (admissible U)

omit [DecidableEq S] in
theorem includes (listedAll : ∀ s, s ∈ symbols) (tips : Tips rank n) :
    tips ∈ assignments U symbols ↔ admissible U tips := by
  rw [assignments,List.mem_filter,Decision.mem_tuples]
  exact ⟨And.right,fun h => ⟨fun _ => listed listedAll _,h⟩⟩

def systems : Menu (Letter rank) (Variables (Fin n) I) :=
  (assignments U symbols).flatMap (fun tips => compile U tips mono is D C)

/-- A finite disjunction of systems of word equations. All implications
    share one word for each output. Each row keeps its own suffixes. -/
theorem reduction (A : Alphabet rank) (listedAll : ∀ s, s ∈ symbols)
    (cover : ∀ i, i ∈ is) :
    HasPrefixAnswer U D C ↔ ∃ sys ∈ systems U mono symbols is D C, Solvable sys := by
  rw [prefix_patterns U A]
  constructor
  · rintro ⟨H,P,fresh,ans⟩
    obtain ⟨Q,same,ok⟩ := number_fresh mono A U P fresh
    rw [← same] at ans
    obtain ⟨tips,σ,allowed,rfl⟩ := as_tuple U mono ok
    obtain ⟨ρ,sys,m,good⟩ :=
      (compile_iff U tips mono is D C A cover).mpr ⟨σ,ans⟩
    exact ⟨sys,List.mem_flatMap.mpr ⟨tips,(includes U _ listedAll tips).mpr allowed,m⟩,ρ,good⟩
  · rintro ⟨sys,m,ρ,good⟩
    obtain ⟨tips,h,compiled⟩ := List.mem_flatMap.mp m
    obtain ⟨σ,ans⟩ :=
      (compile_iff U tips mono is D C A cover).mp ⟨ρ,sys,compiled,good⟩
    exact ⟨_,_,(test_iff U tips σ).mp ((includes U _ listedAll tips).mp h),ans⟩

end JCA.Monadic
