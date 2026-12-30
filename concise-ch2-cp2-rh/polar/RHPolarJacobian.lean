import RHPolarSpeed
import RHPolarFactor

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Change of variable for the radial coefficient. The three angular
    factors use the same radius. The variable measured here is twice
    the unit-area parameter. No power of S or C is prescribed. -/
def PolarVolume (Q : X → X → Prop) (e o r J d a : X) :=
  ∃ p b v, PolarFactor Q e o r p ∧ am_mul Q e o p J b ∧ IntrinsicSum Q v v d ∧
    am_mul Q e o b v a

theorem polar_cube_single (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o x a) (g : hs_cube Q e o x b) : SameRow Q a b := by
  obtain ⟨i,ii,ia⟩ := h
  obtain ⟨j,jj,jb⟩ := g
  exact am_congr w ia jb am_refl (am_congr w ii jj am_refl am_refl)

/-- Fixing the product of the cubic radius and density determines
    twice the volume, including when that product is zero. -/
theorem polar_volume_iff (w : rw_marked Q e o f M D P)
    (rp : hs_cube Q e o r p) (pj : am_mul Q e o p J b)
    (bd : am_mul Q e o b d z) (rd : Aligned Q e d) :
    PolarVolume Q e o r J d a ↔ IntrinsicSum Q a a z := by
  have ar : Aligned Q e r := by
    obtain ⟨_,rr,_⟩ := rp
    exact ad_axis w rr
  constructor
  · rintro ⟨_,_,_,rr,pj',vv,va⟩
    have bb := am_congr w pj' pj (polar_cube_single w ((polar_factor_iff w ar).mp rr) rp) am_refl
    have ba := am_move w va bb am_refl am_refl
    exact ag_distrib w vv ba ba bd
  intro aa
  obtain ⟨v,_,vv,_⟩ := polar_half w rd
  obtain ⟨i,vi,_⟩ := am_total w (ad_axis w bd) v
  have ia := ri_half_unique w (ag_distrib w vv vi vi bd) aa am_refl
  exact ⟨p,b,v,(polar_factor_iff w ar).mpr rp,pj,vv,am_move w vi am_refl am_refl ia⟩

/-- J = (C²)³ and C² D = 1. The factors for both signs are identical:
    twice the volume is rho³ J D = rho³ (C²)² = S³ C. -/
theorem polar_jacobian (w : rw_marked Q e o f M D P)
    (cc : am_mul Q e o c c m) (md : am_mul Q e o m d e)
    (rr : Aligned Q e r) (cr : am_mul Q e o c r s) (mj : hs_cube Q e o m J) :
    ∃ p b k y z a, hs_cube Q e o r p ∧ am_mul Q e o p J b ∧ am_mul Q e o b d z ∧
      am_mul Q e o m m k ∧ am_mul Q e o p k z ∧ hs_cube Q e o s y ∧ am_mul Q e o y c z ∧
      PolarVolume Q e o r J d a ∧ IntrinsicSum Q a a z ∧
      (∀ h, PolarVolume Q e o r J d h ↔ IntrinsicSum Q h h z) ∧
      (∀ h, PolarVolume Q e o r J d h → SameRow Q h a) ∧
      (SameRow Q a o ↔ SameRow Q r o) := by
  have rc := ad_axis w cc
  have rm := ad_axis w md
  have rd := ad_axis w (am_reverse w md)
  obtain ⟨k,mm,mk⟩ := mj
  obtain ⟨p,rp,ap⟩ := denominator_cube w rr
  obtain ⟨b,pj,_⟩ := am_total w ap J
  obtain ⟨z,pk,_⟩ := am_total w ap k
  have dj := contact_path w (am_reverse w md) mk am_one_left
  have bd := am_compose w pj (aq_comm w dj (am_closed w mk (am_closed w mm rm))) pk
  obtain ⟨l,cm,_⟩ := am_total w rc m
  have cl : hs_cube Q e o c l := ⟨m,cc,cm⟩
  have lc := am_compose w (aq_comm w cm rm) cc mm
  obtain ⟨y,pl,_⟩ := am_total w ap l
  have sy := hs_cube_product w rp cl (aq_comm w cr rr) pl
  have yc := am_compose w pl lc pk
  have rk := am_closed w mm rm
  obtain ⟨a,_,aa,one⟩ := polar_half w (am_closed w pk rk)
  have iff := fun h => polar_volume_iff (a:=h) w rp pj bd rd
  refine ⟨p,b,k,y,z,a,rp,pj,bd,mm,pk,sy,yc,(iff a).mpr aa,aa,iff,
    fun h vol => one h ((iff h).mp vol),?_⟩
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have nm := fun h => am_one_live w ((am_zero w md).mpr (.inl h))
  have nk := fun h => ((am_zero w mm).mp h).elim nm nm
  constructor
  · intro az
    have zz := (an_group w).single ((ag_rows w az az am_refl).mp aa) zero
    exact (hs_cube_zero w rp).mp (((am_zero w pk).mp zz).resolve_right nk)
  intro rz
  exact ri_half_unique w aa zero ((am_zero w pk).mpr (.inl ((hs_cube_zero w rp).mpr rz)))

#print axioms PolarVolume
#print axioms polar_cube_single
#print axioms polar_volume_iff
#print axioms polar_jacobian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
