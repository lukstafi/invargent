import InvarGenT.Native.Guard

namespace InvarGenT.Native.Guard
open Controls Runtime Formula

inductive Addr where
  | zero | one | input | doubled | fn | box | test

def entry : Store Addr := fun _ => .zero
def foreign : Name → Addr := fun _ => .zero
def calls : Calls Addr := fun _ _ _ => False
def ext : External := fun _ _ _ => False
def stage1 (dom : Int → Prop) := entry.publish [(1,.fn)] [(1,scheme dom)]
def stage2 (dom : Int → Prop) := (stage1 dom).publish [(2,.box)] [(2,singleton seed)]
def inside := entry.extend [(0,.input)]
def localMatch (dom : Int → Prop) := (stage2 dom).extend [(0,.doubled)]

def heap (w : Nat) (n : Int) (dom : Int → Prop) : Heap Addr
  | .zero => .integer 0
  | .one => .integer 1
  | .input => .integer n
  | .doubled => .integer (wrap w (n+n))
  | .fn => .closure entry pack
  | .box => .block pick (fun _ => .doubled)
  | .test => .closure (stage2 dom) branches

variable {dom : Int → Prop} {w : Nat} {n : Int}

theorem represented (h : Fits (w+1) n) : Represented (w+1) (heap (w+1) n dom) := by
  have p : (0 : Int) < 2^w := Int.pow_pos (by decide)
  intro v k e
  cases v <;> cases e
  · unfold Fits
    rw [Int.pow_succ]
    omega
  · unfold Fits
    rw [Int.pow_succ]
    omega
  · exact h
  · exact wrap_fits _ _

theorem wrapped (w : Nat) (n : Int) (dom : Int → Prop) :
    Run ⟨w,true⟩ (heap w n dom) calls inside sum .doubled :=
  .add (m := n) (n := n) (.var 0) (.var 0) rfl rfl (.inl rfl) rfl

theorem boxed (w : Nat) (n : Int) (dom : Int → Prop) :
    Run ⟨w,true⟩ (heap w n dom) calls (stage1 dom) (instanceOf n) .box :=
  .apply (n := 1) (p := fun _ => .bind 0) (m := fun _ => 0)
    (l := fun _ => Fin.elim0) (r := fun _ => Fin.elim0) (e := fun _ => make)
    (saved := entry) (arg := .input) (u := Fin.elim0) (w := Fin.elim0)
    (a₁ := Fin.elim0) (a₂ := Fin.elim0)
    0 (.var 1) (.lit rfl) rfl (.bind 0 Addr.input) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (.block (ws := fun _ => .doubled) (fun _ => wrapped w n dom) rfl)

theorem focus (w : Nat) (n : Int) (dom : Int → Prop) :
    Start ⟨w,true⟩ (heap w n dom) calls foreign entry (program dom n) (stage2 dom) answer :=
  .later (.define (v := .fn) (.closure rfl) (.bind 1 Addr.fn))
    (.later (.define (boxed w n dom) (.bind 2 Addr.box)) .definition)

theorem registered (w : Nat) (n : Int) (dom : Int → Prop) :
    Matches (heap w n dom) (pattern 0) .box [(0,.doubled)] :=
  Matches.block (heap := heap w n dom) (k := pick) (args := fun _ => .bind 0)
    (v := .box) (fields := fun _ => Addr.doubled) (vs := fun _ => [(0,Addr.doubled)])
    rfl (fun _ => .bind 0 Addr.doubled)

theorem enters (pos : 1 ≤ wrap w (n+n)) :
    Path ⟨w,true⟩ (heap w n dom) calls (stage2 dom) answer (localMatch dom) .reject :=
  .next .here (.arm (p := pattern) (m := count) (l := left) (r := right) (e := body)
    (saved := stage2 dom) (fn := .test) 0 (.closure rfl) (.var 2) rfl (registered w n dom)
    (.inr ⟨rfl, fun _ => ⟨.one,.doubled,1,wrap w (n+n),.lit rfl,.var 0,rfl,rfl,pos⟩⟩))

theorem first_overflow (bad : ¬ Fits w (n+n)) :
    Start ⟨w,false⟩ (heap w n dom) calls foreign entry (program dom n) (stage1 dom) (instanceOf n) ∧
    Path ⟨w,false⟩ (heap w n dom) calls (stage1 dom) (instanceOf n) inside sum ∧
    Overflow ⟨w,false⟩ (heap w n dom) calls inside sum := by
  refine ⟨.later (.define (v := .fn) (.closure rfl) (.bind 1 Addr.fn)) .definition, ?_,
    .add (m := n) (n := n) (.var 0) (.var 0) rfl rfl bad⟩
  have step : Step ⟨w,false⟩ (heap w n dom) calls (stage1 dom) (instanceOf n) inside make :=
    .arm (n := 1) (p := fun _ => .bind 0) (m := fun _ => 0)
      (l := fun _ => Fin.elim0) (r := fun _ => Fin.elim0) (e := fun _ => make)
      (saved := entry) (arg := .input) 0 (.var 1) (.lit rfl) rfl (.bind 0 Addr.input)
      (.inr ⟨rfl, fun j => Fin.elim0 j⟩)
  exact .next (.next .here step) (.direct (.field ⟨0,by decide⟩))

end InvarGenT.Native.Guard

namespace InvarGenT.Native.Guard
open Runtime Controls Formula
variable {dom : Int → Prop} {w : Nat} {n : Int}

private theorem no_calls {h : Heap Addr} : Contract plain ext h calls :=
  fun _ _ _ _ _ _ _ step => step.elim

/-- Once the constructor stores a nonpositive value, the match is safe
    even at the smallest word, whose double wraps to zero. -/
theorem match_safe (ok : wrap w (n+n) ≤ 0) {η f}
    (path : Path ⟨w,true⟩ (heap w n dom) calls (stage2 dom) answer η f) :
    ¬ Bad ⟨w,true⟩ ext plain (heap w n dom) calls η f := by
  let s := Config.mk w true
  let Γ : Env := fun x t => x = 2 ∧ t = seed
  have stored : Has plain ext (s.view (heap w n dom)) .box seed := by
    apply Has.close
    exact .block (k := pick) (fields := fun _ => Addr.doubled) () (wrap w (n+n)) ok
      (fun _ => Has.close (.integer _))
  have env : Models (Has plain ext (s.view (heap w n dom))) (stage2 dom) Γ := by
    rintro _ _ ⟨rfl,rfl⟩
    exact stored
  have ready : Ready plain ext (s.view (heap w n dom)) (stage2 dom) (s.shadow answer) :=
    ⟨Γ,false,.int 0,env,.app (match_typed Γ s) (.var ⟨rfl,rfl⟩)⟩
  exact (safety (fun _ _ _ => trivial) no_calls ready path).2.1

theorem reaches_iff (w : Nat) (n : Int) (dom : Int → Prop) :
    (∃ η, Path ⟨w,true⟩ (heap w n dom) calls (stage2 dom) answer η .reject) ↔
      1 ≤ wrap w (n+n) := by
  constructor
  · rintro ⟨_,path⟩
    exact Int.le_of_not_gt fun h => match_safe (by omega) path .reject
  · exact fun h => ⟨_, enters h⟩

/-- The wrapper's argument is the only input. The characterization
    covers the entire signed domain admitted by the written scheme. -/
theorem boundary (lo : -(2^(w+1)) ≤ n) (hi : n ≤ 0) :
    Checked Valid plain empty (program nonpos n) ∧
    Represented (w+1) (heap (w+1) n nonpos) ∧
    Start ⟨w+1,true⟩ (heap (w+1) n nonpos) calls foreign entry (program nonpos n)
      (stage2 nonpos) answer ∧
    ((∃ η, Path ⟨w+1,true⟩ (heap (w+1) n nonpos) calls (stage2 nonpos) answer η .reject) ↔
      -(2^(w+1)) < n ∧ n < -(2^w)) := by
  have pos : (0 : Int) < 2^(w+1) := Int.pow_pos (by decide)
  exact ⟨accepted hi, represented ⟨lo,by omega⟩, focus _ _ _,
    (reaches_iff ..).trans (double_positive lo hi)⟩

def input : Int := -4611686018427387903

/-- The five-line source in guard.gadt. No external values or calls. -/
theorem guard63 :
    Checked Valid plain empty (program nonpos input) ∧
    Represented 62 (heap 62 input nonpos) ∧
    wrap 62 (input+input) = 2 ∧
    Start ⟨62,true⟩ (heap 62 input nonpos) calls foreign entry (program nonpos input)
      (stage2 nonpos) answer ∧
    Path ⟨62,true⟩ (heap 62 input nonpos) calls (stage2 nonpos) answer
      (localMatch nonpos) .reject ∧
    Bad ⟨62,true⟩ ext plain (heap 62 input nonpos) calls (localMatch nonpos) .reject :=
  ⟨accepted (by decide), represented (w := 61) (by decide), by decide, focus _ _ _,
    enters (by decide), .reject⟩

/-- The stronger precondition suffices on every heap and for every
    possible choice of matching arm. -/
theorem protected_safe (h : limited w n) {heap : Heap Addr} {δ e η f}
    (focus : Start ⟨w+1,true⟩ heap calls foreign entry (program (limited w) n) δ e)
    (path : Path ⟨w+1,true⟩ heap calls δ e η f) :
    ¬ Bad ⟨w+1,true⟩ ext plain heap calls η f ∧ ¬ Overflow ⟨w+1,true⟩ heap calls η f := by
  have supplied : ∀ i ∈ program (limited w) n,
      Supplies plain ext ((Config.mk (w+1) true).view heap) foreign i := by
    intro i mem
    simp only [program,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> trivial
  have accurate : Accurate plain ext ((Config.mk (w+1) true).view heap) :=
    fun _ _ _ => trivial
  have ready := (focus.replay accurate no_calls supplied
    (checked_programs_are_typable valid_reliable (protected_accepts h)) (fun _ _ m => m.elim)).2
  have ok := safety accurate no_calls ready path
  exact ⟨ok.2.1,ok.2.2 rfl⟩

end InvarGenT.Native.Guard
