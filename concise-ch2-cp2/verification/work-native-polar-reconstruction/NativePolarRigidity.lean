import NativePolarRigidityCore
import NativePolarSquareBound

/-! Algebraic preservation of the squared-radius test makes every
scalar symmetry continuous. Consequently the two Gaussian actions give
all symmetries of the completed scalars and all marked incidence maps. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram
open NativeCompletedScalarAlgebra
open NativeCauchyScalarCompleteness (Converges representative_converges)
open NativeCauchyScalars (imag)
open NativeIncidencePlane (ChartMap)

namespace ScalarSymmetry
variable {σ : Scalar → Scalar} (h : ScalarSymmetry σ)
include h

theorem converges_iff (f : Nat → Scalar) (x : Scalar) :
    Converges (fun n => σ (f n)) (σ x) ↔ Converges f x := by
  constructor
  · intro hf ε he
    obtain ⟨N,hN⟩ := hf (ε/2) (by grind)
    exact ⟨N,fun n hn => close_above_inside (show ε/2<ε by grind)
      ((h.inside_iff _ _ _).mp (inside_of_close (hN n hn)))⟩
  · intro hf ε he
    obtain ⟨N,hN⟩ := hf (ε/2) (by grind)
    exact ⟨N,fun n hn => close_above_inside (show ε/2<ε by grind)
      ((h.inside_iff _ _ _).mpr (inside_of_close (hN n hn)))⟩

theorem continuous : GaussianContinuous σ :=
  fun a => (h.converges_iff _ _).mpr (representative_converges a)

theorem rigid : (∀ x, σ x=x) ∨ ∀ x, σ x=star x := by
  rcases h.gaussian_cases with he|he
  · exact .inl (gaussian_maps h.continuous identity.continuous he)
  · exact .inr (gaussian_maps h.continuous conjugation.continuous he)

end ScalarSymmetry

theorem scalar_symmetry_iff (σ : Scalar → Scalar) :
    ScalarSymmetry σ ↔ σ=id ∨ σ=star := by
  constructor
  · intro h
    exact h.rigid.imp (fun he => funext he) (fun he => funext he)
  · rintro (rfl|rfl)
    · exact ScalarSymmetry.identity
    · exact ScalarSymmetry.conjugation

variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}

theorem Relabel.rigid (r : Relabel Q R) (C : ChartMap Q) (D : ChartMap R)
    (he : r.send C.E=D.E) (hf : r.send C.F=D.F) :
    (∀ a b, r.send (C.xy a b)=D.xy a b) ∨
    ∀ a b, r.send (C.xy a b)=D.xy (star a) (star b) := by
  obtain ⟨σ,hσ,ha,_⟩ := r.semilinear C D he hf
  rcases (scalar_symmetry_iff σ).mp hσ with rfl|rfl
  · exact .inl ha
  · exact .inr ha

/-- The two actions actually occur. A single further imaginary-axis
observation distinguishes them, and every marked map agrees with one. -/
theorem two_marked_relabels (C : ChartMap Q) (D : ChartMap R) :
    ∃ r s : Relabel Q R,
      r.send C.E=D.E ∧ r.send C.F=D.F ∧ s.send C.E=D.E ∧ s.send C.F=D.F ∧
      r.Acts C D id ∧ s.Acts C D star ∧
      r.send (C.axisPoint imag)≠s.send (C.axisPoint imag) ∧
      ∀ t : Relabel Q R, t.send C.E=D.E → t.send C.F=D.F →
        t.send=r.send ∨ t.send=s.send := by
  obtain ⟨r,h₁,h₂,ha,hr⟩ := ScalarSymmetry.identity.realize C D
  obtain ⟨s,h₃,h₄,hb,hs⟩ := ScalarSymmetry.conjugation.realize C D
  refine ⟨r,s,h₁,h₂,h₃,h₄,ha,hb,?_,?_⟩
  · intro he
    change r.send (C.xy imag 0)=s.send (C.xy imag 0) at he
    rw [ha,hb,D.xy_iff] at he
    have hi : NativeGaussianRational.imag=NativeGaussianRational.star NativeGaussianRational.imag :=
      NativeCauchyScalars.embed_injective he.1
    have hn : (1 : Rat)= -1 := congrArg NativeGaussianRational.Scalar.im hi
    grind only
  · intro t he hf
    rcases t.rigid C D he hf with h|h
    · exact .inl (funext (hr t h))
    · exact .inr (funext (hs t h))

#print axioms ScalarSymmetry.converges_iff
#print axioms ScalarSymmetry.continuous
#print axioms ScalarSymmetry.rigid
#print axioms scalar_symmetry_iff
#print axioms Relabel.rigid
#print axioms two_marked_relabels
end Concise.NativeIncidenceDiagram
