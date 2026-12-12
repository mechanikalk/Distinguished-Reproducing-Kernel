import NativeRealKernel
import NativeQuaternionObstruction
import NativeOctonionExclusion

/-! The ordered convolution evaluates the kernel of the entering state.
A return event calculates the entire output, including the supplied next
state, using the same sample assignment as its definedness guard. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeCarriedConvolution
open NativeCompletedScalarAlgebra
open NativeSampling (Sampling)
universe u v
variable {Ω : Type u} {X V : Type} {State : Type v}
abbrev Kernel (X V : Type) := X → X → V

structure Rule (Ω : Type u) (X V : Type) where
  kernel : Kernel X V
  zero : V
  nonzero : kernel ≠ (fun _ _ => zero)
  combine : V → V → V
  sample : Ω → X
  eval : (Ω → V) → V → Prop
  unique : ∀ {g a b}, eval g a → eval g b → a=b

def Calculates (R : Rule Ω X V) (k l : Kernel X V) : Prop :=
  ∀ x y, R.eval (fun t => R.combine (k x (R.sample t)) (k (R.sample t) y)) (l x y)

def Action (R : Rule Ω X V) (carry : State → Kernel X V) (next : State → State)
    (p : State) (out : Kernel X V × State) : Prop :=
  Calculates R (carry p) out.1 ∧ next p=out.2

theorem deterministic (R : Rule Ω X V) (carry : State → Kernel X V) (next : State → State)
    (p : State) (a b : Kernel X V × State) (ha : Action R carry next p a)
    (hb : Action R carry next p b) : a=b :=
  Prod.ext (funext fun x => funext fun y => R.unique (ha.1 x y) (hb.1 x y)) (ha.2.symm.trans hb.2)

structure Domain (R : Rule Ω X V) (carry : State → Kernel X V)
    (extra : State → Prop) (next : State → State) where
  admitted : State → Prop
  carries : ∀ s, admitted s → carry s=R.kernel ∧ extra s
  defined : ∀ s, admitted s → ∃ out, Action R carry next s out
  prior : ∀ s, admitted s → ∃ p, admitted p ∧ Action R carry next p (R.kernel,s)

variable {R : Rule Ω X V} {carry : State → Kernel X V} {extra : State → Prop} {next : State → State}

def Reproduces (R : Rule Ω X V) := Calculates R R.kernel R.kernel

theorem of_admitted (D : Domain R carry extra next) {s : State} (h : D.admitted s) :
    Reproduces R := by
  obtain ⟨p,hp,he,_⟩ := D.prior s h
  rw [(D.carries p hp).1] at he
  exact he

def Admits (R : Rule Ω X V) : Prop :=
  ∃ (T : Type) (k : T → Kernel X V) (e : T → Prop) (n : T → T)
    (D : Domain R k e n), ∃ s, D.admitted s

theorem admits_iff (R : Rule Ω X V) : Admits R ↔ Reproduces R := by
  constructor
  · rintro ⟨_,_,_,_,D,_,h⟩
    exact of_admitted D h
  · intro h
    let D : Domain R (fun _ : Unit => R.kernel) (fun _ => True) id := {
      admitted := fun _ => True
      carries := fun _ _ => ⟨rfl,trivial⟩
      defined := fun s _ => ⟨(R.kernel,s),h,rfl⟩
      prior := fun s _ => ⟨s,trivial,h,rfl⟩ }
    exact ⟨Unit,_,_,_,D,(),trivial⟩

theorem empty_of_failure (h : ¬ Admits R) (D : Domain R carry extra next) :
    ∀ s, ¬ D.admitted s := fun _ hs => h ((admits_iff _).mpr (of_admitted D hs))

abbrev RealPoint (d : Nat) := {x : NativeRealKernel.Vec d // NativeRealKernel.Real x}
abbrev HamiltonPoint (d : Nat) := {x : NativeQuaternion.Vec d // NativeQuaternion.Real x}
abbrev FanoPoint := {x : NativeOctonion.Horizontal // NativeOctonion.IsReal x}

def realRule (n p : Nat) (S : Sampling Ω) (label : Ω → RealPoint (n+2)) :
    Rule Ω (RealPoint (n+2)) Scalar where
  kernel x y := NativeRealKernel.kernel p x.val y.val
  zero := 0
  nonzero := by
    intro h
    let e : RealPoint (n+2) := ⟨_,NativeRealKernel.e_real n 0 star_zero⟩
    have he : NativeRealKernel.kernel p (NativeRealKernel.e n 0) (NativeRealKernel.e n 0)=0 :=
      congrFun (congrFun h e) e
    rw [NativeRealKernel.target,show (1 : Scalar)+0*0=1 by grind only,
      Lean.Grind.Semiring.one_pow] at he
    exact zero_ne_one he.symm
  combine a b := a*b
  sample := label
  eval := S.eval
  unique := S.unique

def quaternionRule (n : Nat) (S : Sampling Ω) (label : Ω → HamiltonPoint (n+2)) :
    Rule Ω (HamiltonPoint (n+2)) NativeQuaternion.Q where
  kernel x y := NativeQuaternion.kernel x.val y.val
  zero := NativeQuaternion.zero
  nonzero := by
    intro h
    let e : HamiltonPoint (n+2) := ⟨_,NativeQuaternion.e_real n 0 star_zero⟩
    have he := congrArg NativeQuaternion.Q.re (congrFun (congrFun h e) e)
    exact zero_ne_one (he.symm.trans (NativeQuaternion.marker_target n 0))
  combine := NativeQuaternion.mul
  sample := label
  eval := NativeQuaternion.Evaluates S
  unique := NativeQuaternion.eval_unique S

def octonionRule (S : Sampling Ω) (label : Ω → FanoPoint) :
    Rule Ω FanoPoint NativeOctonion.Horizontal where
  kernel x y := NativeOctonion.kernel x.val y.val
  zero := NativeOctonion.e 0
  nonzero := by
    intro h
    let e : FanoPoint := ⟨_,NativeOctonion.e_real 0 star_zero⟩
    have he := congrArg Prod.fst (congrFun (congrFun h e) e)
    exact zero_ne_one (he.symm.trans (NativeOctonion.origin_target 0))
  combine := NativeOctonion.octMul
  sample := label
  eval := NativeOctonion.Eval S
  unique := NativeOctonion.eval_unique S

theorem real_iff (n p : Nat) (S : Sampling Ω) (label : Ω → RealPoint (n+2)) :
    Admits (realRule n p S label) ↔ NativeRealKernel.Reproduction S p (fun t => (label t).val) := by
  rw [admits_iff]
  exact ⟨fun h => ⟨fun t => (label t).property,fun x y hx hy => h ⟨x,hx⟩ ⟨y,hy⟩⟩,
    fun h x y => h.2 _ _ x.property y.property⟩

theorem quaternion_iff (n : Nat) (S : Sampling Ω) (label : Ω → HamiltonPoint (n+2)) :
    Admits (quaternionRule n S label) ↔
    NativeQuaternion.FullReproduction S (fun t => (label t).val) := by
  rw [admits_iff]
  exact ⟨fun h => ⟨fun t => (label t).property,fun x y hx hy => h ⟨x,hx⟩ ⟨y,hy⟩⟩,
    fun h x y => h.2 _ _ x.property y.property⟩

theorem octonion_iff (S : Sampling Ω) (label : Ω → FanoPoint) :
    Admits (octonionRule S label) ↔ NativeOctonion.FullReproduction S (fun t => (label t).val) := by
  rw [admits_iff]
  exact ⟨fun h x y hx hy => h ⟨x,hx⟩ ⟨y,hy⟩,fun h x y => h _ _ x.property y.property⟩

theorem real_empty (n p : Nat) (hp : 2≤p) (S : Sampling Ω) (label : Ω → RealPoint (n+2)) :
    ¬ Admits (realRule n p S label) :=
  fun h => NativeRealKernel.no_reproduction S p hp _ ((real_iff n p S label).mp h)

theorem quaternion_empty (n : Nat) (S : Sampling Ω) (label : Ω → HamiltonPoint (n+2)) :
    ¬ Admits (quaternionRule n S label) :=
  fun h => NativeQuaternion.no_full_reproduction S _ ((quaternion_iff n S label).mp h)

theorem octonion_empty (S : Sampling Ω) (label : Ω → FanoPoint) :
    ¬ Admits (octonionRule S label) :=
  fun h => NativeOctonion.no_full S _ (fun t => (label t).property) ((octonion_iff S label).mp h)

end Concise.NativeCarriedConvolution
