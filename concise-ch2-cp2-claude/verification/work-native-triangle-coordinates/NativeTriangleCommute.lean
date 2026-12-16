import NativeTriangleInvariant

/-! The symmetry condition characterizes commutativity even when no quarter turn exists. One quarter turn with agreement at just two inputs also suffices. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}


variable (h : FactorGeometry Q e f o)
include h

theorem agreement_skew (g : UnitAgreement Q e) (rt : Radial Q e t)
    (ax : Adjoint Q e f x y) (s : Plus Q e f x y o) : CommutesAt Q e f t x := by
  apply skew_commute h.spine rt _ ax s
  intro i j ai ij
  obtain ⟨_,mul⟩ := h.spine.product ai.radial rt
  exact ⟨_,agreement_units h g ai ij mul,mul⟩

theorem agreement_abelian (g : UnitAgreement Q e) : Abelian Q e f := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have mixed : MixedCommute Q e f o := fun a k s => agreement_skew h g a.radial k s
  intro t x y tx
  obtain ⟨rt,rx⟩ := product_axes tx
  obtain ⟨_,a⟩ := adjoint_exists p rx
  obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx a.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
  obtain ⟨_,_,bd,z,rest⟩ := skew_split p a tr double
  obtain ⟨_,v⟩ := p.product tr.1 rt
  have u := mixed_centre p mixed (a.add p (a.reverse p) tr (ops.commute p.origin tr)) v
  obtain ⟨_,tx',xt⟩ := skew_halve p rt double (skew_sum p rest ⟨_,u,v⟩ (agreement_skew h g rt bd z))
  exact p.incidence.rays.single tx' tx ▸ xt

theorem invariance_iff : RadialInvariance Q ↔ Abelian Q e f :=
  ⟨fun g _ _ _ => agreement_abelian h (invariant_agreement h g),abelian_invariance h⟩

theorem agreement_iff : UnitAgreement Q e ↔ RadialInvariance Q :=
  ⟨fun g => abelian_invariance h (fun k => agreement_abelian h g k),invariant_agreement h⟩

theorem rigid_frame_iff : RigidFrame Q e i ↔ RadialInvariance Q ∧ PhaseImage Q e i := by
  refine ⟨fun g => ⟨abelian_invariance h (rigid_frame h g).1,g.1⟩,?_⟩
  exact fun ⟨r,t⟩ => ⟨t,fun D M d a m u _ _ _ _ => invariant_agreement h r D M d a m u⟩

omit h in
theorem invariant_datum : PlaneTests Q e f o ∧ RadialInvariance Q ↔ DualTests Q e f o := by
  constructor
  · rintro ⟨p,g⟩
    exact ⟨p,(dilation_abelian p.geometry.spine p.geometry.anchor).mpr ((invariance_iff p.geometry).mp g)⟩
  rintro ⟨p,g⟩
  exact ⟨p,(invariance_iff p.geometry).mpr ((dilation_abelian p.geometry.spine p.geometry.anchor).mp g)⟩

omit h in
theorem invariant_phase : PlaneTests Q e f o ∧ (∃ i, RigidFrame Q e i) ↔ PhaseTests Q e f o := by
  constructor
  · rintro ⟨p,i,r⟩
    obtain ⟨c,q⟩ := rigid_frame p.geometry r
    exact phase_tests_iff.mpr ⟨invariant_datum.mp ⟨p,abelian_invariance p.geometry c⟩,i,
      phase_generator p.geometry.spine p.geometry.anchor q⟩
  intro g
  obtain ⟨d,i,t⟩ := phase_tests_iff.mp g
  exact ⟨g.1,i,(rigid_frame_iff g.1.geometry).mpr ⟨(invariant_datum.mpr d).2,(phase_tests_generator g).mp t⟩⟩

#print axioms agreement_skew
#print axioms agreement_abelian
#print axioms invariance_iff
#print axioms agreement_iff
#print axioms rigid_frame_iff
#print axioms invariant_datum
#print axioms invariant_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
