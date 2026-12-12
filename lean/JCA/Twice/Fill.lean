import JCA.Twice.Inspect

namespace JCA.Twice
open Words PairWords
open Groups (Ports)
variable {A S B : Type} {rank : S → Nat} {m k n : Nat}
    (s : Signature rank) (b : Letter rank)

theorem of_play (w : Fin n → Word rank) (u : Ports n (Tree rank)) (r : Fin n → Tree rank)
    {P : Wire n → Pattern rank B} (mem : inst P (play s b w u r)) :
    Example s b P := by
  refine ⟨_,graph (wires n) (model s b w r),?_⟩
  rw [(graph_presents listed _).eq]
  refine ⟨fun _ => ⟨⟨_,possible s b w (fun i _ => low s b i) r,
    (meet_iff _).mpr fun _ _ => rfl⟩,?_⟩,_,possible s b w u r,mem⟩
  rintro a ⟨θ,ha⟩ h
  apply (pins_iff s b a).mpr
  intro i j
  have eq := (meet_iff a).mp h i j
  simp only [ha,model,eval_spell,Pattern.eval_lift,Pattern.eval] at eq ⊢
  exact left_cancel _ eq

def lookup (a : Fin n → Tree rank) (j : Nat) :=
  if h : j < n then a ⟨j,h⟩ else s.base

@[simp] theorem found (a : Fin n → Tree rank) (i : Fin n) : lookup s a i.val = a i :=
  dif_pos i.isLt

namespace Table
variable (t : Table A m k) (w : Group m k → Word rank) (r : Group m k → Tree rank)

/-- Read a hole from the address of its first occurrence. At each
    exceptional input record only the part following the first gg. -/
def fill : Address → Tree rank
  | .datum x => lookup s (fun i => applyWord (w i) (low s b i)) x
  | .last x | .marker x _ => lookup s r x
  | .output x u => lookup s (fun i => applyWord (w i) (targets s b t.gates r i u)) x

theorem filled : draw (m := m) (k := k) (fill s b t w r) = r := by
  funext i
  simp [draw,fill]

def sends := fun (i : Group m k) (j : Groups.Port i) => targets s b t.gates r i j.val

theorem sends_copy (j : Fin k) (a : Fin 4) :
    targets s b t.gates r (cell m j a) 1 =
      targets s b t.gates r (home t.gates j a) (cell m j a).val := by
  rw [secondTarget,home,basic]

end Table
end JCA.Twice
