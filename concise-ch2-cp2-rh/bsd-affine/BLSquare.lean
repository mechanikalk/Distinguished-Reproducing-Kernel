import BLSquareReturn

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- At a retained prime the second weight uses the full projective
    count. The second column step supplies F(p²) + p = F(p)². -/
theorem bl_grid_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (coeff : BOData Q e o G) (ret : BLReturn Q e o (BUCoeff Q e o A B h) G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (count : BUCount Q e o A B p N) (pp : am_mul Q e o p p d) (gd : G d v) :
    am_mul Q e o p N v := by
  have data := (bu_reading w hA hB mask).1
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨T,_,hT,single⟩ := bu_count w hA hB hp
  have hN := count_move w hT (single p N am_refl count)
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have rp := cd_axis w hp.1
  obtain ⟨z,Nz⟩ := grp.reversible.onto N o
  have hz := whole_neg w (.inl hN) Nz
  have rz := am_star_axis w (whole_real w hz)
  obtain ⟨r,pz⟩ := plus p z
  obtain ⟨l,re⟩ := plus r e
  obtain ⟨R,ep⟩ := plus e p
  have Nl := az_rotate w (az_rotate w Nz (an_swap w pz) (zero p).1) re (an_swap w ep)
  obtain ⟨j,two⟩ := plus e e
  obtain ⟨x,b,step⟩ := norm_step_total w rz rp e e
  obtain ⟨u,c,next⟩ := norm_step_total w rz rp x b
  have first : BQRepeat Q e o p z e x b :=
    fun _ start add => add o e e e x b (start o am_refl) (zero e).1 step
  have second : BQRepeat Q e o p z j u c :=
    fun S start add => add e j x b u c (first S start add) two next
  have rx := am_star_axis w (whole_real w (bu_signed w hp.1 hz first).1)
  have ru := am_star_axis w (whole_real w (bu_signed w hp.1 hz second).1)
  have fp : BUCoeff Q e o A B h p x :=
    bu_at w hp (.inr ⟨keep,N,z,b,count,Nz,first⟩) rx
  have miss : ¬ CountDvd Q e o p e := by
    rintro ⟨_,ha,pa⟩
    exact hp.2.2.1 (factor_one w hp.1 ha pa).1
  have fd : BUCoeff Q e o A B h d u :=
    bu_push ⟨hp,ri_two_live w two,rpow_succ (rpow_one w rp) two pp,count_one w,miss,
      am_one_right w (cd_axis w (count_mul w hp.1 hp.1 pp))⟩
      (.inr ⟨keep,N,z,c,count,Nz,second⟩) unit (am_one_right w ru)
  obtain ⟨y,gp⟩ := coeff.1 p hp.1 hp.2.1
  have xy := bl_prime w data unit coeff ret hp fp gp
  have ry := am_star_axis w (whole_real w (coeff.2.1 p y hp.1 hp.2.1 gp))
  obtain ⟨t,yx,_⟩ := am_total w ry x
  obtain ⟨s,ut⟩ := plus u t
  have sv := bl_square w data unit coeff ret hp pp fp gp fd gd yx ut
  obtain ⟨k,xx,_⟩ := am_total w rx x
  obtain ⟨a,px,_⟩ := am_total w rp x
  have xl := continuant_first w step pz re
  have up := continuant w pz re step next (am_one_right w rp) (am_move w xx xl am_refl am_refl)
  have ps := az_rotate w (an_swap w up) ut (ad_right w grp xy xx yx px)
  obtain ⟨g,pN,_⟩ := am_total w rp N
  obtain ⟨J,pR,_⟩ := am_total w rp R
  have xN := an_swap w ((ag_rows w am_refl xl am_refl).mpr Nl)
  have ag := ag_distrib w xN px pN pR
  have av := defect_assoc w ps sv (ag_distrib w ep (am_one_right w rp) pp pR)
  exact am_move w pN am_refl am_refl (grp.cancel ag av am_refl)

#print axioms bl_grid_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
