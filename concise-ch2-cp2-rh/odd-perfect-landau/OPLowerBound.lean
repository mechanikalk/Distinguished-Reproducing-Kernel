import OPLowerRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Doubling the product by h gives (p + 2)x. If p were at most x,
    this product would reach (p + 2)p, strictly above p². -/
theorem op_lower_back (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (hh : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (zz : IntrinsicSum Q z z r) (hH : rc_count Q e o h)
    (bound : Smaller Q e o r q) : Smaller Q e o x p := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have hg := count_add w hp hd pd
  have hx := count_add w hH hH hh
  obtain ⟨i,_,gi⟩ := cd_mul w hg hx
  have gx := am_move w gi am_refl am_refl (law.single (ag_distrib w hh gh gh gi) zz)
  apply (op_bound w hp hx).resolve_left
  intro px
  obtain ⟨y,_,gp⟩ := cd_mul w hg hp
  obtain ⟨v,hv,dp⟩ := cd_mul w hd hp
  have qy : Smaller Q e o q y :=
    ⟨v,hv,aq_live w dp (roc_live w (count_one w) two) np,ad_right w law pd pp dp gp⟩
  obtain ⟨k,hk,_,rk⟩ := bound
  exact read_no_back w qy (within_trans w (op_within_mul w hg px gp gx) ⟨k,hk,rk⟩)

/-- A positive even input has x + 2 ≤ 2x ≤ x². Hence (p + 2)x
    is at most p(x + 2), which reaches at most p·x², below p². -/
theorem op_lower_forward (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (hh : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (zz : IntrinsicSum Q z z r) (hH : rc_count Q e o h)
    (nx : ¬ SameRow Q x o) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e p) : Smaller Q e o r q := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have hg := count_add w hp hd pd
  have hx := count_add w hH hH hh
  have ha := count_mul w hx hx xx
  obtain ⟨i,_,gi⟩ := cd_mul w hg hx
  have gx := am_move w gi am_refl am_refl (law.single (ag_distrib w hh gh gh gi) zz)
  have dx := divisor_within w hd nx ⟨h,hH,(ri_double w two).mpr hh⟩
  have xp := within_trans w (count_square_bound w hx xx) ⟨e,count_one w,ae⟩
  obtain ⟨y,xd⟩ := law.reversible.toProbeSum.total x d
  obtain ⟨v,_,dv⟩ := cd_mul w hd hx
  have yv := (op_shift w xd ((ri_double w two).mp dv)).mpr dx
  have va := op_within_mul w hx dx (aq_comm w dv (cd_axis w hx)) xx
  obtain ⟨u,_,du⟩ := cd_mul w hd hp
  obtain ⟨b,_,px⟩ := cd_mul w hp hx
  obtain ⟨j,_,py⟩ := cd_mul w hp (count_add w hx hd xd)
  have bv := ad_right w law pd px dv gx
  have bu := ag_distrib w xd px (aq_comm w du (cd_axis w hp)) py
  have rj := (op_shift w bv bu).mpr (op_within_mul w hd xp dv du)
  obtain ⟨s,_,pa⟩ := cd_mul w hp ha
  have js := op_within_mul w hp (within_trans w yv va) py pa
  have sq : Smaller Q e o s q :=
    ⟨p,hp,np,ag_distrib w ae pa (am_one_right w (cd_axis w hp)) pp⟩
  apply (op_bound w (count_mul w hp hp pp) (count_mul w hg hx gx)).resolve_left
  intro qr
  exact read_no_back w sq (within_trans w qr (within_trans w rj js))

#print axioms op_lower_back
#print axioms op_lower_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
