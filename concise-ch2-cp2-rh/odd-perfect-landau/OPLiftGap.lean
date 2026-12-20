import OPLooseRoot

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

/-- Expand a shift on the unit column before reducing by any divisor. -/
theorem op_lift_expand (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (pd : IntrinsicSum Q p d g)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s) :
    ∃ j v r m, am_mul Q e o p a j ∧ IntrinsicSum Q b j v ∧ am_mul Q e o p h r ∧
      am_mul Q e o r r m ∧ IntrinsicSum Q v m s := by
  have law := an_group w
  have hx := count_add w hh hh dbl
  have ha := count_mul w hx hx xx
  obtain ⟨r,hr,ph⟩ := cd_mul w hp hh
  have xz := an_swap w (ad_right w law pd ph ((ri_double w two).mpr dbl) gh)
  have hz := count_add w hx hr xz
  obtain ⟨k,_,xr⟩ := cd_mul w hx hr
  obtain ⟨l,_,zx⟩ := cd_mul w hz hx
  obtain ⟨i,_,zr⟩ := cd_mul w hz hr
  obtain ⟨m,_,rr⟩ := cd_mul w hr hr
  obtain ⟨t,_,px⟩ := cd_mul w hp hx
  obtain ⟨j,_,pa⟩ := cd_mul w hp ha
  have ax := ad_right w law xz xx (aq_comm w xr (cd_axis w hr)) zx
  have km := ad_right w law xz xr rr zr
  have li := ag_distrib w xz zx zr zz
  have rt := ag_distrib w dbl ph ph px
  have kj := ad_right w law rt (aq_comm w xr (cd_axis w hr))
    (aq_comm w xr (cd_axis w hr)) (am_compose w px xx pa)
  obtain ⟨u,aj⟩ := law.reversible.toProbeSum.total a j
  have lk := bezout_translate w kj ax aj
  have um := bezout_translate w km lk li
  obtain ⟨v,bj⟩ := law.reversible.toProbeSum.total b j
  have ev := az_rotate w (an_swap w ae) aj bj
  have vm := bezout_translate w um ev (an_swap w ce)
  exact ⟨j,v,r,m,pa,bj,ph,rr,vm⟩

/-- If x=2h and z=(p+2)h then N(z)=N(x)+p*x²+(p*h)².
    The last term disappears in the square divisibility test. -/
theorem op_lift_gap (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : rc_count Q e o p) (pd : IntrinsicSum Q p d g) (pp : am_mul Q e o p p q)
    (hh : rc_count Q e o h) (dbl : IntrinsicSum Q h h x) (gh : am_mul Q e o g h z)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s) :
    ∃ j v, am_mul Q e o p a j ∧ IntrinsicSum Q b j v ∧
      (CountDvd Q e o q s ↔ CountDvd Q e o q v) := by
  have hx := count_add w hh hh dbl
  have ha := count_mul w hx hx xx
  obtain ⟨j,v,r,m,pa,bj,ph,rr,vm⟩ := op_lift_expand w two hp pd hh dbl gh xx ae zz ce
  have hr := count_mul w hp hh ph
  have hj := count_mul w hp ha pa
  have qm := op_pair_dvd w hp hr (show CountDvd Q e o p r from ⟨h,hh,ph⟩)
    ⟨h,hh,ph⟩ pp rr
  exact ⟨j,v,pa,bj,fun qs => cd_diff w (count_mul w hp hp pp)
    (count_add w (rc_succ ha ae) hj bj) qm qs (an_swap w vm),fun qv => cd_add w qv qm vm⟩

#print axioms op_lift_expand
#print axioms op_lift_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
