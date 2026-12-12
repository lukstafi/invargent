import InvarGenT.Rational.Radius
import InvarGenT.Rational.Polynomial
import InvarGenT.Rational.Irrational

namespace InvarGenT.Rational
namespace Numbers
variable (M : Numbers)

def Small (i : Int) (x : M.V) := M.le x (M.cast i) ∧ M.le (M.neg x) (M.cast i)

theorem some_bound (x : M.V) : ∃ i : Int, 0 < i ∧ M.Small i x := by
  refine ⟨max 1 (max (M.ceil x) (M.ceil (M.neg x))),by omega,?_⟩
  rw [Small,M.ceil_le,M.ceil_le]
  omega

theorem small_near {x u : M.V} {i : Int} (bound : M.Small i x)
    (near : M.Near (M.cast 1) x u) : M.Small (i+1) u := by
  have a := M.add_le near.2 bound.1
  have b := M.add_le near.1 bound.2
  rw [Axis.sub,M.assoc,M.comm (M.neg x),M.add_neg,M.zero,M.cast_add,Int.add_comm] at a
  rw [Axis.sub,M.comm x,M.assoc,M.add_neg,M.zero,M.cast_add,Int.add_comm] at b
  exact ⟨a,b⟩

theorem prod_sub (x y z : M.V) :
    M.prod x (M.sub y z) = M.sub (M.prod x y) (M.prod x z) := by
  rw [Axis.sub,M.distribute,Axis.neg,M.prod_mul_right]; rfl

theorem nonneg_sub {x y : M.V} (h : M.le x y) : M.le (M.cast 0) (M.sub y x) := by
  rw [Axis.sub,M.shift_right,M.neg_neg,M.zero_left]; exact h

theorem le_of_sub {x y : M.V} (h : M.le (M.cast 0) (M.sub y x)) : M.le x y := by
  rwa [Axis.sub,M.shift_right,M.neg_neg,M.zero_left] at h

theorem prod_mono (order : M.Positive) {x y z : M.V} (hx : M.le (M.cast 0) x)
    (yz : M.le y z) : M.le (M.prod x y) (M.prod x z) :=
  M.le_of_sub (by rw [← M.prod_sub]; exact order _ _ hx (M.nonneg_sub yz))

theorem prod_error (order : M.Positive) {x y v r : M.V} {i : Int}
    (radius : M.Pos r) (bound : M.Small i x) (near : M.Near r y v) :
    M.Near (M.mul i r) (M.prod x y) (M.prod x v) := by
  have half {a b c : M.V} (pos : M.le (M.cast 0) a) (small : M.le a (M.cast i))
      (d : M.le (M.sub b c) r) : M.le (M.sub (M.prod a b) (M.prod a c)) (M.mul i r) := by
    rw [← M.prod_sub,← M.prod_cast]
    apply M.trans (M.prod_mono order pos d)
    rw [M.prod_comm,M.prod_comm (M.cast i)]
    exact M.prod_mono order (M.strict_of_not radius) small
  rcases M.total (M.cast 0) x with pos|neg
  · exact ⟨half pos bound.1 near.1,half pos bound.1 near.2⟩
  · have pos := (M.reverse _ _).mpr neg
    rw [M.neg_cast,Int.neg_zero] at pos
    have eq (b c : M.V) :
        M.sub (M.prod (M.neg x) b) (M.prod (M.neg x) c) =
          M.sub (M.prod x c) (M.prod x b) := by
      rw [← M.prod_sub,Axis.neg,M.prod_mul,← Axis.neg,M.prod_sub,M.opposite]
    have a := half pos bound.2 near.2
    have b := half pos bound.2 near.1
    rw [eq] at a b
    exact ⟨a,b⟩

theorem product_radius (order : M.Positive) (x y : M.V) {ε : M.V} (pos : M.Pos ε) :
    ∃ δ, M.Pos δ ∧ ∀ u v, M.Near δ x u → M.Near δ y v →
      M.Near ε (M.prod x y) (M.prod u v) := by
  obtain ⟨i,ip,hx⟩ := M.some_bound x
  obtain ⟨j,jp,hy⟩ := M.some_bound y
  have size : 0 < i + (j+1) := by omega
  let r := M.divide (i+(j+1)) ε
  have radius : M.Pos r := M.pos_divide pos size
  obtain ⟨δ,d,one,small⟩ := M.minimum M.one_pos radius
  refine ⟨δ,d,?_⟩
  intro u v a b
  have first := M.prod_error order radius hx (b.weaken small)
  have last := M.prod_error order radius (M.small_near hy (b.weaken one)) (a.weaken small)
  rw [M.prod_comm v x,M.prod_comm v u] at last
  have both := first.trans last
  rwa [← M.add_mul,M.divisible size] at both

end Numbers
end InvarGenT.Rational

namespace InvarGenT.Rational.Term

def slots : Term → List Nat
  | .var (.num i) => [i]
  | .plus s t | .times s t => s.slots ++ t.slots
  | _ => []

variable {M : Numbers}

theorem continuous (order : M.Positive) (ρ : Nat → M.V) (ι : Integers) (s : Term)
    {ε : M.V} (pos : M.Pos ε) :
    ∃ δ, M.Pos δ ∧ ∀ τ, (∀ i ∈ s.slots, M.Near δ (ρ i) (τ i)) →
      M.Near ε (s.eval M ρ ι) (s.eval M τ ι) := by
  induction s generalizing ε with
  | var v =>
    cases v with
    | num i => exact ⟨ε,pos,fun _ h => h i (.head _)⟩
    | int i => exact ⟨ε,pos,fun _ _ => Axis.near_self pos _⟩
  | rat => exact ⟨ε,pos,fun _ _ => Axis.near_self pos _⟩
  | plus s t ih jh =>
    have two : (0 : Int) < 2 := by decide
    have radius := M.pos_divide pos two
    obtain ⟨a,ha,left⟩ := ih radius
    obtain ⟨b,hb,right⟩ := jh radius
    obtain ⟨δ,d,lo,hi⟩ := M.minimum ha hb
    refine ⟨δ,d,fun τ near => ?_⟩
    have l := left τ (fun _ m => (near _ (List.mem_append_left _ m)).weaken lo)
    have r := right τ (fun _ m => (near _ (List.mem_append_right _ m)).weaken hi)
    have sum := l.plus r
    rw [M.twice,M.divisible two] at sum
    exact sum
  | times s t ih jh =>
    obtain ⟨_,radius,product⟩ := M.product_radius order (s.eval M ρ ι) (t.eval M ρ ι) pos
    obtain ⟨a,ha,left⟩ := ih radius
    obtain ⟨b,hb,right⟩ := jh radius
    obtain ⟨δ,d,lo,hi⟩ := M.minimum ha hb
    exact ⟨δ,d,fun τ near => product _ _
      (left τ (fun _ m => (near _ (List.mem_append_left _ m)).weaken lo))
      (right τ (fun _ m => (near _ (List.mem_append_right _ m)).weaken hi))⟩

theorem persist (order : M.Positive) {ρ : Nat → M.V} {ι : Integers} {s t : Term}
    (strict : ¬ M.le (s.eval M ρ ι) (t.eval M ρ ι)) :
    ∃ δ, M.Pos δ ∧ ∀ τ, (∀ i ∈ s.slots ++ t.slots, M.Near δ (ρ i) (τ i)) →
      ¬ M.le (s.eval M τ ι) (t.eval M τ ι) := by
  obtain ⟨_,radius,stable⟩ := Axis.strict_stable strict
  obtain ⟨a,ha,left⟩ := s.continuous order ρ ι radius
  obtain ⟨b,hb,right⟩ := t.continuous order ρ ι radius
  obtain ⟨δ,d,lo,hi⟩ := M.minimum ha hb
  exact ⟨δ,d,fun τ near => stable _ _
    (left τ (fun _ m => (near _ (List.mem_append_left _ m)).weaken lo))
    (right τ (fun _ m => (near _ (List.mem_append_right _ m)).weaken hi))⟩

end InvarGenT.Rational.Term
