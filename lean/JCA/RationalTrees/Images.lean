import JCA.RationalTrees.Shapes

namespace JCA.RationalTrees
open RationalReplay

variable {X Q : Type} {m : Monitor X} {l r : Q → T X} {s : Trace X}
    {b : Bool} {i j : Idx} {a c d e f g x y : T X}

abbrev Image (l r : Q → T X) (b : Bool) := orient b (GeneratedF l r)

namespace Image

theorem fork (left : Image l r b a c) (right : Image l r b d e) :
    Image l r b (fork a d) (fork c e) := by
  cases b <;> simp only [Image,orient,Bool.false_eq_true,if_false,if_true] at * <;>
    apply GeneratedF.node <;> intro j <;>
    split <;> assumption

theorem tick (h : Image l r b a c) : Image l r b (tick a) (tick c) := by
  cases b
  · exact .node .tick _ _ (fun _ => h)
  · exact .node .tick _ _ (fun _ => h)

theorem cons (h₁ : Image l r b a c) (h₂ : Image l r b d e)
    (h₃ : Image l r b f g) (h₄ : Image l r b x y) :
    Image l r b (cons a d f x) (cons c e g y) := by
  cases b <;> simp only [Image,orient,Bool.false_eq_true,if_false,if_true] at * <;>
    apply GeneratedF.node <;> intro j <;>
    simp only [four] <;> split <;> first | assumption | split <;>
      first | assumption | split <;> assumption

theorem nullary {a : Letter X} {xs : Fin (arity a) → T X} (h : arity a = 0) :
    Image l r b (.node a xs) (.node a xs) := by
  have vacuous (j : Fin (arity a)) : False := by have := j.isLt; omega
  cases b <;> exact GeneratedF.node _ _ _ (fun i => (vacuous i).elim)

end Image

theorem diagonal_time (m : Monitor X) (b i n) :
    Image l r false (time m b i n) (time m b i n) := by
  induction n with
  | zero => exact Image.nullary rfl
  | succ _ ih => exact ih.tick

theorem diagonal_paint (m : Monitor X) (b i t) :
    Image l r false (paint m b i t) (paint m b i t) := by
  induction t with
  | bud => exact Image.nullary rfl
  | fork _ _ ih jh => exact ih.fork jh

def Handles (l r : Q → T X) (m : Monitor X) (s : Trace X) :=
  ∀ p, Image l r m.flip (localPair m s p).1 (localPair m s p).2

theorem AllPorts.handles {tr : Monitor X → Trace X} (ports : AllPorts l r tr) (m) :
    Handles l r m (tr m) := by
  intro p
  obtain ⟨q,eq⟩ := ports m p
  have h := GeneratedF.slot (l := l) (r := r) q
  unfold pair swapIf at eq
  unfold Image orient
  split at eq
  · rename_i yes
    rw [if_pos yes,← (Prod.mk.inj eq).1,← (Prod.mk.inj eq).2]
    exact h
  · rename_i no
    rw [if_neg no,← eq]
    exact h

namespace Handles
variable (ports : Handles l r m s)
include ports

theorem update {u : Trace X} (exit : u.exit = s.exit) (stamp : u.stamp = s.stamp) :
    Handles l r m u := by
  intro p
  have e := ports p
  cases p <;> simp only [localPair,exit,stamp] <;> exact e

theorem tags (h : near i j) : Image l r m.flip (tag m false i) (tag m true j) :=
  ports (.tag i j h)

theorem forward_time (h : up i j) (n : Nat) :
    Image l r m.flip (time m false i n) (time m true j (n+1)) := by
  induction n with
  | zero => simpa only [localPair,if_pos h] using ports (.clock i j (.inl h))
  | succ _ ih => exact ih.tick

theorem backward_time (h : down i j) (n : Nat) :
    Image l r m.flip (time m false i n) (time m true j n) := by
  induction n with
  | zero =>
    have nu : ¬ up i j := fun e => up_ne_down e h
    simpa only [localPair,if_neg nu] using ports (.clock i j (.inr h))
  | succ _ ih => exact ih.tick

theorem grow (h : up i j) {t u : Shape} (e : Shape.Grow t u) :
    Image l r m.flip (paint m false i t) (paint m true j u) := by
  induction e with
  | keep => exact ports (.payload i j (.inl h))
  | split => exact ports (.grow i j h)
  | fork _ _ ih jh => exact ih.fork jh

theorem recolour (h : near i j) (t : Shape) :
    Image l r m.flip (paint m false i t) (paint m true j t) := by
  induction t with
  | bud => exact ports (.payload i j h)
  | fork _ _ ih jh => exact ih.fork jh

theorem cross (h : bridge j) (t : Shape) :
    Image l r m.flip t.plain (paint m true j t) := by
  induction t with
  | bud => exact ports (.cross j h)
  | fork _ _ ih jh => exact ih.fork jh

end Handles
end JCA.RationalTrees
