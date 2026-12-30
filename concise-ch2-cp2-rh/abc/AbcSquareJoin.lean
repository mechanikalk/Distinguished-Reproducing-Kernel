import AbcTail

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j k l t u v x y z : X}

/-- Expand the two squares through the common product ac.
    The difference b may lie anywhere on the scalar axis. -/
theorem abc_axis_difference (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rc : Aligned Q e c)
    (sum : IntrinsicSum Q a b c) (plus : IntrinsicSum Q a c l)
    (aa : am_mul Q e o a a u) (cc : am_mul Q e o c c v)
    (bl : am_mul Q e o b l x) : IntrinsicSum Q u x v := by
  have rb := ad_axis w bl
  obtain ⟨d,ac,_⟩ := am_total w ra c
  obtain ⟨h,ba,_⟩ := am_total w rb a
  obtain ⟨m,bc,_⟩ := am_total w rb c
  have uh := ad_right w (an_group w) sum aa ba (aq_comm w ac rc)
  have dm := ad_right w (an_group w) sum ac bc cc
  exact az_rotate w uh (ag_distrib w plus ba bc bl) dm

theorem abc_square_difference (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (sum : IntrinsicSum Q a b c) (plus : IntrinsicSum Q a c l)
    (aa : am_mul Q e o a a u) (cc : am_mul Q e o c c v)
    (bl : am_mul Q e o b l x) : IntrinsicSum Q u x v :=
  abc_axis_difference w (cd_axis w ha) (cd_axis w hc) sum plus aa cc bl

/-- With u = a² and v = c², the two gaps x + 2u = z and
    x + z = 2v give z² = x² + (2u)(2v) = x² + (2ac)². -/
theorem abc_square_join (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (aa : am_mul Q e o a a u) (cc : am_mul Q e o c c v)
    (ac : am_mul Q e o a c t) (diff : IntrinsicSum Q u x v)
    (sum : IntrinsicSum Q u v z) (dbl : IntrinsicSum Q t t y)
    (xx : am_mul Q e o x x i) (yy : am_mul Q e o y y j)
    (zz : am_mul Q e o z z k) : IntrinsicSum Q i j k := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨U,uu⟩ := plus u u
  obtain ⟨V,vv⟩ := plus v v
  have xU := az_rotate w (an_swap w diff) uu (an_swap w sum)
  have xz := az_rotate w (an_swap w diff) sum vv
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  obtain ⟨r,_,dd⟩ := cd_mul w hd hd
  obtain ⟨s,_,uv⟩ := cd_mul w (count_mul w ha ha aa) (count_mul w hc hc cc)
  have tt := aq_quad w aa cc ac ac uv
  have dt := (ri_double w two).mpr dbl
  have rs := aq_quad w dt dt dd tt yy
  have UV := aq_quad w dd uv ((ri_double w two).mpr uu) ((ri_double w two).mpr vv) rs
  exact abc_axis_difference w (ad_axis w xx) (ad_axis w zz) xU xz xx zz UV

#print axioms abc_axis_difference
#print axioms abc_square_difference
#print axioms abc_square_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
