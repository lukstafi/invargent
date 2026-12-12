import JCA.BinaryCode.Apply.Bounds
import JCA.RationalTransfer.Pins

namespace JCA.BinaryCode
open RationalReplay RationalWire
open RationalCode (nodes nodes_sub written written_cons)

variable {S X Q : Type} {r : S → Nat}

/-- The right injection names ordinary coordinates. With only these
    variables, replacing every slot by its definition costs nothing. -/
def Ordinary (C : Constraint r (Q ⊕ X)) :=
  ∀ e ∈ C, ∃ t : Eqn r X, e = t.map (Pattern.hole ∘ Sum.inr)

theorem Ordinary.output {C : System X (Q ⊕ X)} (ok : Ordinary C)
    (xs : Binary.Cover X) (b : Bool) : Ordinary (RationalWire.output xs b C) := by
  intro e he
  rcases List.mem_append.mp he with old | added
  · obtain ⟨a,h,rfl⟩ := List.mem_map.mp old
    obtain ⟨t,rfl⟩ := ok a h
    exact ⟨t.map (Pattern.hole ∘ Sum.inl), by simp only [Eqn.map,Pattern.sub_sub]; rfl⟩
  · obtain ⟨⟨m,t⟩,_,rfl⟩ := List.mem_map.mp added
    exact ⟨⟨.hole (test m t),rhs m t (decide (b = m.flip))⟩,rfl⟩

theorem Ordinary.source {G I H : Type} {L : Binary.Layout (G ⊕ I)} {R : Binary.Problem L H}
    (E : R.Index) (b : Bool) : Ordinary (RationalTransfer.conclusion E b) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact ⟨⟨.hole (.inr (i,true)),RationalTransfer.expr (RationalTransfer.expected R b i)⟩,rfl⟩

theorem Ordinary.price (p : Q → Pin r X) {C : Constraint r (Q ⊕ X)} (ok : Ordinary C) :
    written (Code.inlinePins p C) = written C := by
  induction C with
  | nil => rfl
  | cons e C ih =>
    have tail := ih (fun t h => ok _ (.tail _ h))
    obtain ⟨t,rfl⟩ := ok e (.head _)
    unfold Code.inlinePins at *
    rw [List.map_cons,written_cons,written_cons,tail]
    simp only [Eqn.map,nodes_sub,Pattern.sub_sub,Function.comp_apply,Pattern.sub,
      Sum.elim_inr,Pattern.sub_id]

theorem renamed {Y : Type} (C : Constraint r X) (f : X → Y) :
    written (C.map (Eqn.map (Pattern.hole ∘ f))) = written C := by
  induction C with
  | nil => rfl
  | cons e C ih =>
    rw [List.map_cons,written_cons,written_cons,ih]
    simp only [Eqn.map,nodes_sub]

namespace Code

variable (K : Code r)

theorem ordinary_size (p : Q → Pin r X) {C : Constraint r (Q ⊕ X)} (ok : Ordinary C) :
    written (K.out p C) ≤ written C * K.factor := by
  rw [out,renamed,← ok.price p]
  exact K.map_size _

theorem packed_ordinary_size (A : RationalWire.Alphabet bit) (p : Q → Pin r X)
    {C : Constraint r (Q ⊕ X)} (ok : Ordinary C) :
    let e := A.pack (K.out p C)
    nodes e.lhs + nodes e.rhs ≤ written C * K.factor + 2*C.length + 2 := by
  dsimp only
  rw [RationalCode.pack_nodes]
  have len : (K.out p C).length = C.length := by simp [out,map,inlinePins]
  rw [len]
  exact Nat.add_le_add_right (Nat.add_le_add_right (K.ordinary_size p ok) _) _

end Code

end JCA.BinaryCode
