import ParticleGradingReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

/-- For four readings at equal increments starting at the unit, the thermal
    trace vanishes exactly when the second reading doubles to the unit.
    The trace factors as the successor of the fourth count times twice the
    third reading. Both factors acting on that reading are live. -/
theorem particle_contrast_trace (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (unit : SameRow Q I e)
    (steps : IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W) :
    (Blend Q e o e r t k I J N W o ↔ IntrinsicSum Q J J e) ∧
    (IntrinsicSum Q J J e → SameRow Q N o ∧ IntrinsicSum Q J W o) := by
  obtain ⟨ij,jn,nw⟩ := steps
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have add := group.reversible.toProbeSum.total
  have ct := rc_succ (rc_succ (count_one w) two) three
  have ck := rc_succ ct four
  obtain ⟨m,five⟩ := add k e
  have cm := rc_succ ck five
  have rk := am_star_axis w (rc_self w ck)
  obtain ⟨A,jj⟩ := add J J
  obtain ⟨B,nn⟩ := add N N
  have iN := az_rotate w ij (an_swap w jn) jj
  have jw := az_rotate w jn (an_swap w nw) nn
  have rj := (ri_double w two).mpr jj
  have rn := (ri_double w two).mpr nn
  obtain ⟨C,kj,_⟩ := am_total w rk J
  obtain ⟨D,kw,_⟩ := am_total w rk W
  obtain ⟨T,tn,_⟩ := am_total w (am_star_axis w (rc_self w ct)) N
  obtain ⟨U,kb,_⟩ := am_total w rk B
  obtain ⟨Z,mb,_⟩ := am_total w (am_star_axis w (rc_self w cm)) B
  have rr := az_rotate w three two four
  have aa := ad_right w group rr rj rj kj
  have bn := ad_right w group three rn am_one_left tn
  have ub := ad_right w group five kb am_one_left mb
  have cd := ag_distrib w jw kj kw kb
  obtain ⟨R,ab⟩ := add A B
  obtain ⟨S,ad⟩ := add A D
  have it := az_rotate w iN (an_swap w bn) ab
  have as' := az_rotate w aa ad cd
  have sr := az_rotate w (an_swap w as') ab ub
  have rs := an_swap w sr
  have total : Blend Q e o e r t k I J N W Z :=
    ⟨I,A,T,D,R,S,am_one_left,rj,tn,kw,it,ad,rs⟩
  have balance : Blend Q e o e r t k I J N W o ↔ SameRow Q N o := by
    constructor
    · intro hit
      have bo := ((am_zero w mb).mp (particle_blend_same w total hit)).resolve_left (roc_live w ck five)
      exact ((am_zero w rn).mp bo).resolve_left (ri_two_live w two)
    intro no
    have bo := (am_zero w rn).mpr (.inr no)
    have zo := (am_zero w mb).mpr (.inr bo)
    exact ⟨I,A,T,D,R,S,am_one_left,rj,tn,kw,it,ad,(ag_rows w am_refl am_refl zo).mp rs⟩
  have half : SameRow Q N o ↔ IntrinsicSum Q J J e := by
    constructor
    · intro no
      have ia := (rc_add_zero w no).mp iN
      exact (ag_rows w am_refl am_refl (am_trans (am_rev ia) unit)).mp jj
    intro h
    have ae := group.single jj h
    exact group.cancel iN (zero I).2 (am_trans ae (am_rev unit))
  refine ⟨balance.trans half,?_⟩
  intro h
  have no := half.mpr h
  exact ⟨no,(ag_rows w am_refl am_refl ((am_zero w rn).mpr (.inr no))).mp jw⟩

#print axioms particle_contrast_trace

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
