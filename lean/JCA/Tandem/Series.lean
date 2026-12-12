import JCA.Tandem.Three

namespace JCA.Tandem.Series
open Words Pattern
variable {S H : Type} {rank : S → Nat} (s : Signature rank) (n : Nat)

/-- Z₀ = g(a), Hᵢ = Zᵢ for every i, Yᵢ = Zᵢ₊₁ for i < n. -/
def exampleRow : Constraint rank (Place (n+1)) :=
  ⟨hole (z 0),lift s.tip⟩ ::
    ((LowerRun.indices (n+1)).map (fun i => (⟨hole (h i),hole (z i)⟩ : Eqn rank _)) ++
      (LowerRun.indices n).map fun i => ⟨hole (y i.castSucc),hole (z i.succ)⟩)

theorem test (g : Place (n+1) → Tree rank) :
    Holds (exampleRow s n) g ↔ g (z 0) = s.tip ∧
      (∀ i, g (h i) = g (z i)) ∧ ∀ i : Fin n, g (y i.castSucc) = g (z i.succ) := by
  simp only [Holds,exampleRow,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    Pattern.eval,eval_lift,LowerRun.covered,forall_const]

def word (i : Fin (n+1)) := List.replicate (2^i.val) s.g

theorem double (i : Fin n) :
    word s n i.succ = word s n i.castSucc ++ word s n i.castSucc := by
  simp only [word,Fin.val_succ,Nat.pow_succ,Nat.mul_two,
    Direct.Doubling.replicate]
  rfl

theorem fits : Fits s (word s n) (exampleRow s n) := by
  refine ⟨fun i => applyWord (word s n i) s.base,(test ..).mpr ⟨?_,?_,?_⟩⟩
  · rw [point,layout_z]
    rfl
  · simp [point]
  · intro i
    simp only [point,layout_y,layout_z,double,apply_append]

theorem yes : HasAnswer (Growth.pre s (fun _ => 1) (exampleRow s n))
    (Growth.post s (fun _ => 1)) := by
  apply Growth.restore s (fits s n)
  intro i
  rw [word,Growth.tag,← Direct.Doubling.replicate,← Direct.Doubling.replicate,Nat.add_comm]

theorem pair : (packet s (exampleRow s n)).Yes := by
  rw [packet_iff]
  obtain ⟨⟨B,E,h,eq⟩,ok⟩ := solution s _ (fits s n)
  exact ⟨B,E,h,by rwa [eq]⟩

theorem sample_size : mass (exampleRow s n) = 6*n+7 := by
  have sums (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
    induction a <;> simp_all [Nat.add_assoc]
  simp [mass,exampleRow,Colouring.written,Colouring.size,tip_size,List.map_map,
    Function.comp_def,sums,Colouring.sum_of_map _ _ 2 (fun _ => rfl)]
  omega

theorem pair_size (symbols : List S) :
    (packet s (exampleRow s n)).size symbols = symbols.length + 18*n + 21 := by
  rw [packet_size,sample_size]; omega

theorem plain_size (symbols : List S) :
    Direct.size symbols [none,some false,some true]
      (Growth.pre s (fun _ => 1) (exampleRow s n)) (Growth.post s (fun _ => 1)) =
      symbols.length + 26*n + 30 := by
  have p := pair_size s n symbols
  have a : mass (Growth.raise s (fun _ : Fin (n+1) => 1)) = 4*(n+1) := by
    simp [mass,Growth.raise,Colouring.written,List.map_map,Function.comp_def,
      Growth.tag,spell,step_size,base_size,Colouring.size,
      Colouring.sum_of_map _ _ 3 (fun _ => rfl)]
    omega
  have b : mass (Growth.response s (fun _ : Fin (n+1) => 1)) = 4*(n+1) := by
    simp [mass,Growth.response,Colouring.written,List.map_map,Function.comp_def,
      Growth.tag,spell,step_size,Colouring.size,Colouring.sum_of_map _ _ 3 (fun _ => rfl)]
    omega
  simp only [mass,Packet.size,packet,Packet.pre,Packet.post,D,C,Direct.size,Monadic.input,
    Monadic.count,List.map_cons,List.sum_cons,List.map_nil,List.length_cons,List.sum_nil,
    List.length_nil,Growth.pre,Growth.post] at a b p ⊢
  omega

end JCA.Tandem.Series
