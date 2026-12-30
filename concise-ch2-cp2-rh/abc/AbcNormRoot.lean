import AbcRightLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d i j k m n p r s x y z : X}

/-- Invert y modulo the full norm k. The count x times this inverse
    gives one root of minus one simultaneously at every divisor of k. -/
theorem abc_norm_root (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o i j k m s) (legs : AbcLegs Q e o i j k x y z) :
    TurnRoot Q e o k := by
  obtain ⟨hk,nk,_⟩ := abc_positive w point
  obtain ⟨hi,hj,_,_,cop,ij,_⟩ := point
  obtain ⟨hx,hy,_,xx,yy,_⟩ := legs
  have jk := (abc_support_coprime w hi hj ij cop).2
  have yk : CountCoprime Q e o y k :=
    fun h hh dy dk => jk h hh (cd_trans w dy ⟨y,hy,yy⟩) dk
  obtain ⟨t,ht,v,yt,ve⟩ := count_inverse w hy hk nk yk
  obtain ⟨u,hu,xt⟩ := cd_mul w hx ht
  obtain ⟨a,ha,uu⟩ := cd_mul w hu hu
  have hv := count_mul w hy ht yt
  obtain ⟨b,_,vv⟩ := cd_mul w hv hv
  obtain ⟨c,hc,tt⟩ := cd_mul w ht ht
  obtain ⟨h,_,kc⟩ := cd_mul w hk hc
  have ab := ad_right w (an_group w) ij (aq_quad w xt xt xx tt uu) (aq_quad w yt yt yy tt vv) kc
  have be := residue_mul w hk nk ve ve vv am_one_left
  obtain ⟨l,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have hl := residue_add_right w hk nk be ha (an_swap w ab) (an_swap w ae)
  exact ⟨u,a,l,hu,uu,ae,residue_dvd_transport w hk hl ⟨c,hc,kc⟩⟩

/-- An even z would give a root modulo four, where adding one to a
    square gives remainder one or two. -/
theorem abc_norm_odd (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o i j k m s) (legs : AbcLegs Q e o i j k x y z)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e r)
    (four : IntrinsicSum Q r e d) : ¬ CountDvd Q e o n z := by
  rintro ⟨v,hv,nv⟩
  obtain ⟨u,a,b,hu,uu,ae,kb⟩ := abc_norm_root w point legs
  obtain ⟨_,_,_,_,_,zz⟩ := legs
  have hn := rc_succ (count_one w) two
  have nn := roc_live w (count_one w) two
  have hr := rc_succ hn three
  have hd := rc_succ hr four
  have nd := roc_live w hr four
  have double := az_rotate w three two four
  obtain ⟨c,hc,vv⟩ := cd_mul w hv hv
  have dk : CountDvd Q e o d k :=
    ⟨c,hc,aq_quad w nv nv ((ri_double w two).mpr double) vv zz⟩
  have db := cd_trans w dk kb
  rcases count_square_mod_four w two three four hu uu with ao|one
  · have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    have be := residue_add_right w hd nd ao (count_one w) ae oe
    have ed : Smaller Q e o e d := ⟨r,hr,roc_live w hn three,an_swap w four⟩
    exact read_no_back w ed (divisor_within w hd (am_one_live w) (residue_dvd_transport w hd be db))
  have bn := residue_add_right w hd nd one (count_one w) ae two
  have lt : Smaller Q e o n d := ⟨n,hn,nn,double⟩
  exact read_no_back w lt (divisor_within w hd nn (residue_dvd_transport w hd bn db))

/-- Every prime image containing z has generator one modulo four. -/
theorem abc_norm_prime (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o i j k m s) (legs : AbcLegs Q e o i j k x y z)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e r)
    (four : IntrinsicSum Q r e d) (hp : CountPrime Q e o p) (pz : CountDvd Q e o p z) :
    CongruentCount Q e o d p e := by
  have odd := abc_norm_odd w point legs two three four
  obtain ⟨u,a,b,hu,uu,ae,kb⟩ := abc_norm_root w point legs
  obtain ⟨_,_,hz,_,_,zz⟩ := legs
  have pk := cd_trans w pz ⟨z,hz,zz⟩
  have root : TurnRoot Q e o p := ⟨u,a,b,hu,uu,ae,cd_trans w pk kb⟩
  exact ((count_prime_root_iff w hp two three four).mp root).resolve_left
    (fun pn => odd (cd_move w pz pn am_refl))

#print axioms abc_norm_root
#print axioms abc_norm_odd
#print axioms abc_norm_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
