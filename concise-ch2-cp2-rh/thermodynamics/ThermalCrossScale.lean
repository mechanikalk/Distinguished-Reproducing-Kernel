import ThermalFeedbackStages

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

/-- Moving a nonzero factor across a total reciprocal works also
    when both inputs are zero. -/
theorem thermal_cross_recip (w : rw_marked Q e o f M D P)
    (nc : ¬ SameRow Q c o) (cn : am_mul Q e o c n m)
    (ml : ac_recip Q e o m l) (nr : ac_recip Q e o n r) :
    am_mul Q e o c l r := by
  rcases nr with ⟨no,ro⟩|nr
  · have lo := (ac_recip_zero w ml).mpr ((am_zero w cn).mpr (.inr no))
    exact am_move w (am_zero_right w (ad_axis w cn)) am_refl (am_rev lo) (am_rev ro)
  rcases ml with ⟨mo,_⟩|ml
  · exact False.elim (am_one_live w ((am_zero w nr).mpr
      (.inl (((am_zero w cn).mp mo).resolve_left nc))))
  have mr := am_compose w cn nr (am_one_right w (ad_axis w cn))
  have rr := ad_axis w (am_reverse w nr)
  exact am_compose w (aq_comm w mr rr) ml (am_one_right w rr)

/-- Multiplication of the two affine forms lifts to exactly the
    same multiplication of their cubes. -/
theorem thermal_cross_cube (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b e) (ca : hs_cube Q e o a A)
    (ea : IntrinsicSum Q e a i) (eb : IntrinsicSum Q e b j)
    (ik : hs_cube Q e o i k) (jh : hs_cube Q e o j h) :
    am_mul Q e o A h k := by
  obtain ⟨_,aj,_⟩ := am_total w (ad_axis w ab) j
  have form := am_move w aj am_refl am_refl ((an_group w).single
    (ag_distrib w eb (am_one_right w (ad_axis w ab)) ab aj) (an_swap w ea))
  obtain ⟨_,ah,_⟩ := am_total w (cube_input w ca).2 h
  exact am_move w ah am_refl am_refl (cube_same w (hs_cube_product w ca jh form ah) ik)

/-- Two reciprocal pairings give opposite scale factors on the two
    readings, with the partner factor acting in the reverse direction. -/
theorem thermal_cross_scale (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b e) (ca : hs_cube Q e o a A) (na : ¬ SameRow Q A o)
    (xv : ap_value Q e o x v a) (yz : ap_value Q e o y z b)
    (kx : ac_compact Q e o x v k) (ky : ac_compact Q e o y z h)
    (lx : ac_partner Q e o x v l) (ly : ac_partner Q e o y z r) :
    am_mul Q e o A h k ∧ ∃ u, am_mul Q e o A l u ∧ IntrinsicSum Q u r o := by
  obtain ⟨i,fi,ik⟩ := (hs_compact w).mp kx
  obtain ⟨j,fj,jh⟩ := (hs_compact w).mp ky
  obtain ⟨s,m,fs,sm,ml⟩ := (hs_partner w).mp lx
  obtain ⟨t,q,ft,tq,qr⟩ := (hs_partner w).mp ly
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨i',ei⟩ := add e a
  obtain ⟨j',ej⟩ := add e b
  have ea := (ag_rows w am_refl am_refl (hs_unique w
    ((hs_affine (sign := true) w).mpr ⟨a,a,xv,am_refl,ei⟩) fi)).mp ei
  have eb := (ag_rows w am_refl am_refl (hs_unique w
    ((hs_affine (sign := true) w).mpr ⟨b,b,yz,am_refl,ej⟩) fj)).mp ej
  refine ⟨thermal_cross_cube w ab ca ea eb ik jh,?_⟩
  obtain ⟨n,en,_⟩ := g.inverse e
  obtain ⟨c,ac,_⟩ := g.inverse a
  obtain ⟨d,bd,_⟩ := g.inverse b
  obtain ⟨C,AC,_⟩ := g.inverse A
  obtain ⟨s',es⟩ := add e c
  obtain ⟨t',et⟩ := add e d
  have ec := (ag_rows w am_refl am_refl (hs_unique w
    ((hs_affine (sign := false) w).mpr ⟨a,c,xv,ac,es⟩) fs)).mp es
  have ed := (ag_rows w am_refl am_refl (hs_unique w
    ((hs_affine (sign := false) w).mpr ⟨b,d,yz,bd,et⟩) ft)).mp et
  have nn := (an_left w en).mpr (an_swap w en)
  have na' := (an_left w en).mpr ac
  have cd := aq_quad w nn ab na' ((an_left w en).mpr bd) am_one_left
  have cn : hs_cube Q e o n n := ⟨e,nn,am_one_right w (ad_axis w nn)⟩
  have neg := (an_left w en).mpr AC
  have cc := hs_cube_product w cn ca na' neg
  have cm := thermal_cross_cube w cd cc ec ed sm tq
  have nc : ¬ SameRow Q C o := fun co =>
    na ((rc_add_zero w co).mp AC)
  have cl := thermal_cross_recip w nc cm ml qr
  obtain ⟨u,al,_⟩ := am_total w (cube_input w ca).2 l
  obtain ⟨_,nu,_⟩ := am_total w (ad_axis w nn) u
  exact ⟨u,al,(an_left w en).mp (am_move w nu am_refl am_refl
    (am_congr w (am_compose w neg al nu) cl am_refl am_refl))⟩

#print axioms thermal_cross_recip
#print axioms thermal_cross_cube
#print axioms thermal_cross_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
