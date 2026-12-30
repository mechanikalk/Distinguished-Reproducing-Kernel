import RHChartDomain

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The origin comparison reads the same multiplier on the first
    coordinate of every lift, including points outside the chart. -/
theorem fixed_carrier (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (hit : ChartLift Q e o R o o i)
    (unit : NormAt Q e o i e) (ra : Aligned Q e A.1) (au : R A U) :
    am_mul Q e o i A.1 U.1 := by
  obtain ⟨_,V,g,s⟩ := hit
  obtain ⟨j,ij,prod⟩ := unit
  have rj := am_star_axis w (am_star_rev w ij)
  obtain ⟨_,ju,_⟩ := am_total w rj U.1
  have uv := hs_second w (carrier_read w sign (lift_image_axis w law ra au) U.2) ij s.1 s.2 ju
  have eq := hs_unique w uv ((law au g _).mp (carrier_read w sign ra A.2))
  have ja := am_move w ju am_refl am_refl eq
  obtain ⟨_,ia,_⟩ := am_total w (ad_axis w prod) A.1
  exact am_move w ia am_refl am_refl (am_rev (am_assoc w prod ja am_one_left ia))

/-- Compare the two summands in the signed form separately. -/
theorem other_form (w : rw_marked Q e o f M D P) {other : Bool}
    (law : hs_preserves Q e o sign R) (hit : ChartLift Q e o R o o i)
    (unit : NormAt Q e o i e) (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (au : R A U) (bv : R B V) (r : X) :
    hs_form Q e o other A B r ↔ hs_form Q e o other U V r := by
  have ia := fixed_carrier w law hit unit ra au
  have ib := fixed_carrier w law hit unit rb bv
  obtain ⟨m,im,norm⟩ := unit
  obtain ⟨c,rc,bc,_⟩ := am_star_total w rb
  obtain ⟨d,ad,_⟩ := am_total w ra c
  obtain ⟨p,mc,_⟩ := am_total w (ad_axis w (am_reverse w norm)) c
  have vp := ac_star_product w im bc ib mc
  have up := aq_quad w norm ad ia mc am_one_left
  obtain ⟨a,xy,_⟩ := ap_total w A.2 B.2
  obtain ⟨b,ab⟩ := hs_sign_total w sign a
  obtain ⟨t,db⟩ := (an_group w).reversible.toProbeSum.total d b
  have test : hs_form Q e o sign A B t := ⟨c,d,a,b,bc,ad,xy,ab,db⟩
  obtain ⟨_,_,_,_,vj,uj,uv,pq,sum⟩ := (law au bv t).mp test
  have row := am_congr w uj up am_refl (am_star_congr w vj vp am_refl)
  have qb := (an_group w).cancel ((ag_rows w row am_refl am_refl).mp sum) db am_refl
  have eq := hs_sign_unique w (hs_reverse_sign w pq) (hs_reverse_sign w ab) qb
  obtain ⟨z,az⟩ := hs_sign_total w other a
  obtain ⟨n,dz⟩ := (an_group w).reversible.toProbeSum.total d z
  have left : hs_form Q e o other A B n := ⟨c,d,a,z,bc,ad,xy,az,dz⟩
  have right : hs_form Q e o other U V n :=
    ⟨p,d,a,z,vp,up,ap_compat w uv am_refl am_refl eq,az,dz⟩
  exact ⟨fun q => ⟨p,d,a,z,vp,up,ap_compat w uv am_refl am_refl eq,az,
    (ag_rows w am_refl am_refl (hs_unique w left q)).mp dz⟩,
    fun q => ⟨c,d,a,z,bc,ad,xy,az,(ag_rows w am_refl am_refl (hs_unique w right q)).mp dz⟩⟩

theorem dual_fixed (w : rw_marked Q e o f M D P)
    (all : hs_defined Q e R) (both : ∀ sign, hs_preserves Q e o sign R) :
    ChartPart Q e o R o o := by
  obtain ⟨U,h⟩ := all (e,o) am_unit
  have pos := (both true h h e).mp (radial_origin w true o).1
  have neg := (both false h h e).mp (radial_origin w false o).1
  have live := ball_lift_live w neg (ro_unit w)
  obtain ⟨_,_,a,b,g,m,xx,ab,d⟩ := pos
  obtain ⟨_,_,_,_,j,p,yy,cd,t⟩ := neg
  have rp := am_congr w p m am_refl (am_star_congr w j g am_refl)
  have cb := (an_group w).cancel ((ag_rows w rp am_refl am_refl).mp t) d am_refl
  have aa := (ag_rows w (ap_unique w yy xx) (am_trans cb (am_rev ab)) am_refl).mp cd
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have u0 := (ah_anisotropic w xx).mp (ri_half_unique w aa (zero o).1 am_refl)
  have ru := ad_axis w m
  exact ⟨U.1,live,U,h,am_one_right w ru,am_move w (am_zero_right w ru) am_refl am_refl (am_rev u0)⟩

/-- Among homogeneous isometries of either sign the stabilizer of the
    carrier line is exactly the intersection of the two groups. -/
theorem dual_stabilizer (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (all : hs_defined Q e R) :
    ChartPart Q e o R o o ↔ ∀ other, hs_preserves Q e o other R := by
  refine ⟨?_,dual_fixed w all⟩
  rintro ⟨i,hit⟩ other A B U V au bv r
  have norm := (fixed_phase w law all hit).1
  constructor
  · intro h
    obtain ⟨ra,rb⟩ := hs_args w h
    exact (other_form w law hit norm ra rb au bv r).mp h
  intro h
  obtain ⟨ru,rv⟩ := hs_args w h
  obtain ⟨_,uv⟩ := hs_total w sign ru rv U.2 V.2
  obtain ⟨ra,rb⟩ := hs_args w ((law au bv _).mpr uv)
  exact (other_form w law hit norm ra rb au bv r).mpr h

#print axioms fixed_carrier
#print axioms other_form
#print axioms dual_fixed
#print axioms dual_stabilizer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
