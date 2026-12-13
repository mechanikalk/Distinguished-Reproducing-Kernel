import NativeWholeBook

/-! Both quantities and both readers are constructed here. Neither a metric
table nor an arithmetic operation is supplied as an extra premise. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Radial)
variable {X : Type} {Q : X → X → Prop} {e f o : X} {K : X → X → X → Prop}

/-- The same sum is read from either graph. Both readers reconstruct K. -/
def ProjectionArithmetic (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  let S := Returned Q e f o
  let R := Residual Q e f o
  Agree S (Projective.spread Q e true) ∧ Agree R (Projective.quadrance Q e true) ∧
  ShearArithmetic Q e f ∧ ShearDecoder S Q e f o ∧ ShearDecoder R Q e f o ∧
  Agree (GraphKernel S true) K ∧ Agree (GraphKernel R true) K ∧
  ∀ x y, AxisValue Q e (S x y) ∧ AxisValue Q e (R x y) ∧
    ∀ s q, S x y s → R x y q →
      StripSum Q e f s q e ∧ ReadAntipode S Projective.plus s q e ∧
        ReadAntipode R Projective.plus s q e

/-- Start from the marked incidence and slide-selected shared edge alone. -/
theorem SharedEdge.projection_arithmetic (g : SharedEdge Q e f o) :
    ProjectionArithmetic Q e f o (Recompute Q (ProbeSymmetry Q) e f o) := by
  have d := single_contact_iff.mp g
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  obtain ⟨ar,read⟩ := g.decode
  obtain ⟨sr,_,sk,_⟩ := read (Returned Q e f o) (.inl (fun _ _ _ => Iff.rfl))
  obtain ⟨qr,_,qk,_⟩ := read (Residual Q e f o) (.inr (fun _ _ _ => Iff.rfl))
  refine ⟨?_,?_,ar,sr,qr,sk,qk,?_⟩
  · exact fun x y s => (returned_spread p a c x y s).trans (normal_spread p a c x y s)
  · exact fun x y q => (residual_quadrance p a c x y q).trans
      (exists_congr fun s => shear_metric p a c (row_factor p a) x y q s)
  have add := p.incidence.projective_plus p.moves
  have ops := Seed.moves p.incidence p.moves
  intro x y
  have val : AxisValue Q e (Returned Q e f o x y) :=
    back_value p a x y (show Radial Q e e from .inl rfl)
  obtain ⟨s,rs,m,one⟩ := val
  obtain ⟨q,h⟩ := ops.solve p.origin rs (show Radial Q e e from .inl rfl)
  have v := (add _ _ _).mpr h
  refine ⟨⟨s,rs,m,one⟩,⟨q,v.2.1,⟨s,m,v.2.1,v.2.2.2⟩,?_⟩,?_⟩
  · rintro w ⟨u,k,rw,link⟩
    obtain rfl := one _ k
    exact ops.cancel p.origin ((add _ _ _).mp ⟨rs,rw,.inl rfl,link⟩) h
  · rintro w z b ⟨u,k,rz,link⟩
    obtain rfl := (one _ k).trans (one _ b).symm
    have sum := (ar.plus _ _ _).mpr ((add _ _ _).mp ⟨(one _ k).symm ▸ rs,rz,.inl rfl,link⟩)
    exact ⟨sum,(sr.plus _ _ _).mpr sum,(qr.plus _ _ _).mpr sum⟩

/-- Alternatively start with the occupied fixed point on its marked site. -/
theorem Reproduces.projection_arithmetic (g : Reproduces K e f o) :
    ProjectionArithmetic (KernelEdges K) e f o K := by
  have site : SharedEdge (KernelEdges K) e f o :=
    shared_iff.mpr ⟨K,g,fun _ _ => Iff.rfl⟩
  obtain ⟨s,r,a,sr,qr,_,_,values⟩ := site.projection_arithmetic
  obtain ⟨_,read⟩ := g.decode
  exact ⟨s,r,a,sr,qr,(read _ (.inl (fun _ _ _ => Iff.rfl))).2.2.1,
    (read _ (.inr (fun _ _ _ => Iff.rfl))).2.2.1,values⟩

#print axioms ProjectionArithmetic
#print axioms SharedEdge.projection_arithmetic
#print axioms Reproduces.projection_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
