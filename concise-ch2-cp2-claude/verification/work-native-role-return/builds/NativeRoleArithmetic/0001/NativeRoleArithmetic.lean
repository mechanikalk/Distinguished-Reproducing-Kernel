import NativeRoleIntersection

/-! Recover both projection graphs and read the same arithmetic in each. The computation uses the recovered incidence directly. -/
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


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def ProjectedLaws (Q : X → X → Prop) (e f o : X) (K : X → X → X → Prop) :=
  let S := Returned Q e f o
  let R := Residual Q e f o
  Agree S (Projective.spread Q e true) ∧ Agree R (Projective.quadrance Q e true) ∧
  ShearArithmetic Q e f ∧ ShearDecoder S Q e f o ∧ ShearDecoder R Q e f o ∧
  Agree (GraphKernel S true) K ∧ Agree (GraphKernel R true) K ∧
  Agree (GraphKernel S false) (ReverseValue Q e K) ∧
  Agree (GraphKernel R false) (ReverseValue Q e K) ∧
  ∀ x y, AxisValue Q e (S x y) ∧ AxisValue Q e (R x y) ∧
    ∀ s q, S x y s → R x y q →
      StripSum Q e f s q e ∧ ReadAntipode S Projective.plus s q e ∧
        ReadAntipode R Projective.plus s q e

theorem projected_laws (d : DualTests Q e f o) (v0 : Agree K (Renew Q e f o)) :
    ProjectedLaws Q e f o K := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  have ar := (measured_iff.mpr d).arithmetic
  have read := fun L => projection_decoder (K:=L) d
  obtain ⟨sr,_,sk,sl⟩ := read (Returned Q e f o) (.inl (fun _ _ _ => Iff.rfl))
  obtain ⟨qr,_,qk,ql⟩ := read (Residual Q e f o) (.inr (fun _ _ _ => Iff.rfl))
  have rev := reverse_agree (Q:=Q) (e:=e) v0
  refine ⟨?_,?_,ar,sr,qr,fun x y z => (sk x y z).trans (v0 x y z).symm,
    fun x y z => (qk x y z).trans (v0 x y z).symm,
    fun x y z => (sl x y z).trans (rev x y z).symm,
    fun x y z => (ql x y z).trans (rev x y z).symm,?_⟩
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


theorem Founded.arithmetic (g : Founded K e f o) :
    ProjectedLaws (Participation K) e f o K :=
  projected_laws g.fixed.tests g.fixed.observed.renew

theorem necessary_arithmetic (v : ∃ L, Alternative Q L e f o) :
    ProjectedLaws Q e f o (Necessary Q e f o) :=
  projected_laws (alternatives_exist.mp v) (necessary_renew (alternatives_exist.mp v))

theorem derives_arithmetic (g : DiagonalClosed Q K e f o) :
    ProjectedLaws Q e f o (Derives Q K e f o) :=
  projected_laws g.tests
    (fun x y z => (g.returns x y z).trans (necessary_renew g.tests x y z))

#print axioms ProjectedLaws
#print axioms projected_laws
#print axioms Founded.arithmetic
#print axioms necessary_arithmetic
#print axioms derives_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
