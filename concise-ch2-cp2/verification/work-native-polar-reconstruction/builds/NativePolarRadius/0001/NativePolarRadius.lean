import NativePolarTerms
import NativePolarInside

/-! An incidence test for a rational squared radius. The second squared
norm fills the difference to the boundary. Both the tolerance and the
points in a test can be read on the same marked axis. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial ChartMap Plus Times Difference Conjugate)
open NativeCompletedScalarAlgebra (Scalar star)
open NativeCauchyScalars (Sequence embed ofSequence imag)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def NormGraph (Q : X → X → Prop) (e f x z : X) :=
  ∃ t, Conjugate Q e f x t ∧ Times Q e f t x z

def Near (Q : X → X → Prop) (e f i x y : X) (ε : Rat) :=
  ∃ d a w b r, Difference Q e f x y d ∧ NormGraph Q e f d a ∧
    NormGraph Q e f w b ∧ Plus Q e f a b r ∧ Written Q e f i (NativeGaussianRational.ofRat ε) r

def Approaches (Q : X → X → Prop) (e f i : X) (u : Nat → X) (x : X) :=
  ∀ ε : Rat, 0<ε → ∃ N, ∀ n, N≤n → u n=x ∨ Near Q e f i (u n) x ε

def Stream (Q : X → X → Prop) (e f i : X) (a : Sequence) (u : Nat → X) :=
  ∀ n, Written Q e f i (a.values n) (u n)

theorem stationary (x : X) : Approaches Q e f i (fun _ => x) x :=
  fun _ _ => ⟨0,fun _ _ => Or.inl rfl⟩

theorem Approaches.tail {u : Nat → X} {x : X} (h : Approaches Q e f i u x)
    (φ : Nat → Nat) (hφ : ∀ n, n≤φ n) : Approaches Q e f i (fun n => u (φ n)) x := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  exact ⟨N,fun n hn => hN _ (Nat.le_trans hn (hφ n))⟩

theorem chart_norm (C : ChartMap Q) (a : Scalar) (z : X) :
    NormGraph Q C.E C.F (C.axisPoint a) z ↔ z=C.axisPoint (star a*a) := by
  constructor
  · rintro ⟨t,h,g⟩
    rw [(C.conjugate _ _).mp h] at g
    exact (C.times _ _ _).mp g
  · rintro rfl
    exact ⟨_,(C.conjugate _ _).mpr rfl,(C.times _ _ _).mpr rfl⟩

theorem chart_near (C : ChartMap Q) (a b : Scalar) (ε : Rat) :
    Near Q C.E C.F (C.axisPoint imag) (C.axisPoint a) (C.axisPoint b) ε ↔ Inside a b ε := by
  constructor
  · rintro ⟨d,r,w,t,z,hd,hr,ht,hp,hz⟩
    obtain ⟨v,rfl⟩ := (C.axis _).mp ht.choose_spec.1.1
    obtain rfl := (C.difference _ _ _).mp hd
    obtain rfl := (chart_norm C _ _).mp hr
    obtain rfl := (chart_norm C _ _).mp ht
    exact ⟨v,(C.axis_eq _ _).mp (((C.plus _ _ _).mp hp).symm.trans ((chart_written C _ _).mp hz))⟩
  · rintro ⟨v,hv⟩
    refine ⟨_,_,C.axisPoint v,_,_,(C.difference _ _ _).mpr rfl,(chart_norm C _ _).mpr rfl,
      (chart_norm C _ _).mpr rfl,(C.plus _ _ _).mpr rfl,(chart_written C _ _).mpr ?_⟩
    rw [hv]

theorem chart_stream (C : ChartMap Q) (a : Sequence) (u : Nat → X) :
    Stream Q C.E C.F (C.axisPoint imag) a u ↔ ∀ n, u n=C.axisPoint (embed (a.values n)) :=
  ⟨fun h n => (chart_written C _ _).mp (h n),fun h n => (chart_written C _ _).mpr (h n)⟩

theorem approaches_axis (C : ChartMap Q) {a : Sequence} {u : Nat → X} {x : X}
    (hu : Stream Q C.E C.F (C.axisPoint imag) a u)
    (h : Approaches Q C.E C.F (C.axisPoint imag) u x) : Radial Q C.E x := by
  obtain ⟨n,hn⟩ := h 1 (by decide)
  rcases hn n (Nat.le_refl _) with he|⟨_,_,_,_,_,hd,_⟩
  · rw [← he,(chart_stream C _ _).mp hu]
    exact C.on_axis _
  · obtain ⟨_,_,hg,_⟩ := hd.2
    exact hg.1

#print axioms NormGraph
#print axioms chart_near
end Concise.NativeIncidenceDiagram
