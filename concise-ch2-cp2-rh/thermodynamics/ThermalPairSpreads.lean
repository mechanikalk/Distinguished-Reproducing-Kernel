import ThermalContactFit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- For complementary first quadrances a+b=1 and a second
    quadrance with 3q=2a, its spread u satisfies 3u=1+2b. -/
theorem thermal_pair_spread (w : rw_marked Q e o f M D P)
    (three : IntrinsicSum Q r e s)
    (ab : IntrinsicSum Q a b e) (ra : am_mul Q e o r a i)
    (sq : am_mul Q e o s q i) (qu : IntrinsicSum Q q u e) :
    ∃ j l, am_mul Q e o r b j ∧ IntrinsicSum Q e j l ∧ am_mul Q e o s u l := by
  obtain ⟨j,rb,_⟩ := am_total w (ad_axis w ra) b
  obtain ⟨l,su,_⟩ := am_total w (ad_axis w sq) u
  have ij := ag_distrib w ab ra rb (am_one_right w (ad_axis w ra))
  have il := ag_distrib w qu sq su (am_one_right w (ad_axis w sq))
  exact ⟨j,l,rb,az_difference w three il ij,su⟩

/-- Multiply the two shifted inputs 1+i and 1+j when i+j=2.
    The cross terms give exactly 3, leaving the product ij. -/
theorem thermal_pair_expand (w : rw_marked Q e o f M D P)
    (three : IntrinsicSum Q r e s)
    (ij : IntrinsicSum Q i j r) (ei : IntrinsicSum Q e i x)
    (ej : IntrinsicSum Q e j y) (xy : am_mul Q e o x y t)
    (ig : am_mul Q e o i j g) :
    IntrinsicSum Q s g t := by
  obtain ⟨k,xj,_⟩ := am_total w (ad_axis w xy) j
  have jk := ad_right w (an_group w) ei am_one_left ig xj
  have xk := ag_distrib w ej (am_one_right w (ad_axis w xy)) xj xy
  have xs := thermal_regroup w ei ij (an_swap w three)
  exact thermal_regroup w xs jk xk

/-- The product of the two second spreads is a strictly increasing
    affine function of the product of the two first spreads.
    The sum of the second spreads is fixed as well. -/
theorem thermal_pair_spreads (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (ab : IntrinsicSum Q a b e) (ra : am_mul Q e o r a i)
    (rb : am_mul Q e o r b j) (sq : am_mul Q e o s q i)
    (sp : am_mul Q e o s p j) (qu : IntrinsicSum Q q u e)
    (pv : IntrinsicSum Q p v e) (af : am_mul Q e o a b F)
    (ug : am_mul Q e o u v G) :
    (∃ l, IntrinsicSum Q u v l ∧ am_mul Q e o s l c) ∧
    ∃ h t, am_mul Q e o c F h ∧ IntrinsicSum Q s h t ∧ am_mul Q e o d G t := by
  obtain ⟨_,x,rb',eb,su⟩ := thermal_pair_spread w three ab ra sq qu
  obtain ⟨_,y,ra',ea,sv⟩ := thermal_pair_spread w three (an_swap w ab) rb sp pv
  have ex := (ag_rows w am_refl (am_congr w rb' rb am_refl am_refl) am_refl).mp eb
  have ey := (ag_rows w am_refl (am_congr w ra' ra am_refl am_refl) am_refl).mp ea
  have ij := ag_distrib w ab ra rb (am_one_right w (ad_axis w ra))
  obtain ⟨l,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  obtain ⟨m,sl,_⟩ := am_total w (ad_axis w sq) l
  have rr := raq_medial w ex ey two (an_swap w ij) (ag_distrib w uv su sv sl)
  have mc := am_congr w (thermal_twice w two rr) four am_refl am_refl
  obtain ⟨h,cf,_⟩ := am_total w (am_closed w four (ad_axis w four)) F
  obtain ⟨t,dg,_⟩ := am_total w (am_closed w nine (ad_axis w nine)) G
  have xy := aq_quad w nine ug su sv dg
  have bj := az_diff_axis w (ad_axis w af) am_unit ab
  have ji := aq_comm w (aq_quad w four af ra rb cf) (am_closed w rb bj)
  exact ⟨⟨l,uv,am_move w sl am_refl am_refl mc⟩,h,t,cf,
    thermal_pair_expand w three (an_swap w ij) ex ey xy ji,dg⟩

#print axioms thermal_pair_spread
#print axioms thermal_pair_expand
#print axioms thermal_pair_spreads
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
