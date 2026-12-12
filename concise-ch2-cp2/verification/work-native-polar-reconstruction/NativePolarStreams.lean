import NativePolarRadius

/-! The only sequences of points needed in these tests are finite
Gaussian drawings, taken one at a time. Limits are tested by incidence.
There is no function identifying an abstract axis with a scalar field. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial Plus Times Conjugate ChartMap)
open NativeCauchyScalars (Sequence ofSequence embed imag)
open NativeCompletedScalarAlgebra (Scalar)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def Arrives (Q : X → X → Prop) (e f i : X) (a : Sequence) (u : Nat → X) (x : X) :=
  Stream Q e f i a u ∧ Approaches Q e f i u x

def GraphClosed (Q : X → X → Prop) (e f i : X) (T : X → X → X → Prop) :=
  ∀ {a b c u v w x y z}, Arrives Q e f i a u x → Arrives Q e f i b v y →
    Arrives Q e f i c w z → (∀ n, T (u n) (v n) (w n)) → T x y z

structure AxisLimits (Q : X → X → Prop) (e f i : X) : Prop where
  complete : ∀ {a u}, Stream Q e f i a u → ∃ x, Approaches Q e f i u x
  unique : ∀ {a u x y}, Arrives Q e f i a u x → Approaches Q e f i u y → x=y
  dense : ∀ x, Radial Q e x → ∃ a u, Arrives Q e f i a u x
  plus : GraphClosed Q e f i (Plus Q e f)
  times : GraphClosed Q e f i (Times Q e f)
  conjugate : ∀ {a b u v x y}, Arrives Q e f i a u x → Arrives Q e f i b v y →
    (∀ n, Conjugate Q e f (u n) (v n)) → Conjugate Q e f x y

private def weave {A : Type} (u v : Nat → A) (n : Nat) :=
  if n%2=0 then u (n/2) else v (n/2)

private theorem weave_cauchy {a b : Sequence} (he : ofSequence a=ofSequence b) :
    NativeCauchyScalars.Cauchy (weave a.values b.values) := by
  apply NativeCauchyScalars.cauchy_of_equivalent a.cauchy
  intro ε hε
  have hd : 0<ε/8 := by grind only
  obtain ⟨N,hN⟩ := a.cauchy _ hd
  obtain ⟨M,hM⟩ := (NativeCauchyScalars.ofSequence_eq_iff _ _).mp he _ hd
  refine ⟨2*(N+M),fun n hn => ?_⟩
  have hu := hN n (n/2) (by omega) (by omega)
  unfold weave
  split
  · grind only
  · have hv := hM (n/2) (by omega)
    have ht := NativeCauchyScalars.norm_sub_triangle (a.values n) (a.values (n/2)) (b.values (n/2))
    grind only

/-- Interleaving forces agreement of all drawings of equivalent
Cauchy sequences. Only uniqueness for a single sequence is used. -/
theorem AxisLimits.agree (h : AxisLimits Q e f i)
    {a b : Sequence} {u v : Nat → X} {x y : X} (he : ofSequence a=ofSequence b)
    (hu : Arrives Q e f i a u x) (hv : Arrives Q e f i b v y) : x=y := by
  let c : Sequence := ⟨weave a.values b.values,weave_cauchy he⟩
  have hc : Stream Q e f i c (weave u v) := by
    intro n
    change Written Q e f i (weave a.values b.values n) _
    unfold weave
    split
    · exact hu.1 _
    · exact hv.1 _
  obtain ⟨z,hz⟩ := h.complete hc
  have even : (fun n => weave u v (2*n))=u := by
    funext n
    rw [weave,if_pos (by omega),show 2*n/2=n by omega]
  have odd : (fun n => weave u v (2*n+1))=v := by
    funext n
    rw [weave,if_neg (by omega),show (2*n+1)/2=n by omega]
  have h₁ := hz.tail (fun n => 2*n) (by intro n; dsimp only; omega)
  have h₂ := hz.tail (fun n => 2*n+1) (by intro n; dsimp only; omega)
  rw [even] at h₁
  rw [odd] at h₂
  exact (h.unique hu h₁).trans (h.unique hv h₂).symm

def Named (Q : X → X → Prop) (e f i : X) (t : Scalar) (x : X) :=
  ∃ a u, ofSequence a=t ∧ Arrives Q e f i a u x

theorem Written.named {a : NativeGaussianRational.Scalar} {x : X}
    (h : Written Q e f i a x) : Named Q e f i (embed a) x :=
  ⟨NativeCauchyScalars.sequenceConstant a,fun _ => x,rfl,fun _ => h,stationary _⟩

theorem AxisLimits.named_unique (h : AxisLimits Q e f i) {a : Scalar} {x y : X}
    (hx : Named Q e f i a x) (hy : Named Q e f i a y) : x=y := by
  obtain ⟨_,_,hx',hu⟩ := hx
  obtain ⟨_,_,hy',hv⟩ := hy
  exact h.agree (hx'.trans hy'.symm) hu hv

#print axioms AxisLimits.agree
#print axioms AxisLimits.named_unique
end Concise.NativeIncidenceDiagram
