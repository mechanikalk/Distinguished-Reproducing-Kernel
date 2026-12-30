import BYScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {g h A B C D' E F G H J N R S T U V W Y Z : X}

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- A line through the point with blank ordinate. The actual
    abscissa is a = ux, its distance from the anchor is b = ur.
    The test does not refer to a trace or a chosen zero. -/
def BYChord (Q : X → X → Prop) (e o n c u x U r m : X) : Prop :=
  ZRational Q e o x ∧ IntrinsicSum Q x n r ∧ ¬ SameRow Q r o ∧
    ∃ a b, am_mul Q e o u x a ∧ BJPoint Q e o c a U ∧
      am_mul Q e o u r b ∧ am_mul Q e o m b U

theorem by_div (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (na : ¬ SameRow Q a o) (b : X) : ∃ x, am_mul Q e o a x b := by
  obtain ⟨v,rv,_,_,av,_⟩ := am_inverse w ra na
  obtain ⟨x,vb,_⟩ := am_total w rv b
  exact ⟨x,bhc_assoc w av vb am_one_left⟩

/-- The same normalization works on every rational abscissa.
    In particular it does not require a square root of the scale. -/
theorem by_coord (w : rw_marked Q e o f M D P)
    (hu : ZRational Q e o u) (nu : ¬ SameRow Q u o) (un : am_mul Q e o u n d)
    (ha : ZRational Q e o a) (ad : IntrinsicSum Q a d b) :
    ∃ x r, ZRational Q e o x ∧ am_mul Q e o u x a ∧ IntrinsicSum Q x n r ∧
      am_mul Q e o u r b ∧ (∀ y, am_mul Q e o u y a → SameRow Q x y) ∧
      ∀ U m, BYChord Q e o n c u x U r m ↔
        BJPoint Q e o c a U ∧ ¬ SameRow Q b o ∧ am_mul Q e o m b U := by
  have ru := zr_axis w hu
  obtain ⟨x,ux⟩ := by_div w ru nu a
  have hx := bp_div w hu ha nu ux
  obtain ⟨r,xr⟩ := (an_group w).reversible.toProbeSum.total x n
  obtain ⟨v,uv,_⟩ := am_total w ru r
  have ur := am_move w uv am_refl am_refl ((an_group w).single (ag_distrib w xr ux un uv) ad)
  refine ⟨x,r,hx,ux,xr,ur,fun _ uy => (am_cancel w nu ux uy).mpr am_refl,?_⟩
  intro U m
  constructor
  · rintro ⟨_,_,nr,A,B,uA,pt,uB,mB⟩
    have Aa := am_congr w uA ux am_refl am_refl
    obtain ⟨_,rU,j,l,⟨s,AA,As⟩,UU,jc⟩ := pt
    exact ⟨⟨ha,rU,j,l,⟨s,am_move w AA Aa Aa am_refl,am_move w As Aa am_refl am_refl⟩,
      UU,jc⟩,aq_live w ur nu nr,
      am_move w mB am_refl (am_congr w uB ur am_refl am_refl) am_refl⟩
  rintro ⟨pt,nb,mb⟩
  exact ⟨hx,xr,fun ro => nb ((am_zero w ur).mpr (.inr ro)),a,b,ux,pt,ur,mb⟩

#print axioms BYChord
#print axioms by_div
#print axioms by_coord
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
