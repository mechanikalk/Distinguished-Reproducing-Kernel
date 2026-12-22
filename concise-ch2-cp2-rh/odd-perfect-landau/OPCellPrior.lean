import OPCellPriorStep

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

variable {G : X → X → Prop} {L W : X}

theorem op_cell_prior_hit (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o) (jl : Smaller Q e o j L)
    (dist : OPGridDist Q e o m o j n) : CountDvd Q e o n W := by
  refine op_cell_prior_step w hm run hj nj jl dist (count_one w)
    (am_one_right w (cd_axis w (op_cell_prior_count w dist))) ?_
  exact fun _ _ s _ prev => ⟨s,(op_cell_prior_cache w hm prev).2.1,am_one_left⟩

/-- The position mx+1 has digits x and one. Its distance from
    the origin therefore reads the return at x. -/
theorem op_cell_prior_point (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m L)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Smaller Q e o x m)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    ∃ b j, am_mul Q e o m x b ∧ IntrinsicSum Q b e j ∧
      Smaller Q e o j L ∧ OPGridDist Q e o m o j n := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨v,hv,ve⟩ := (rc_cases hx).resolve_left nx
  have em := op_limit_strict w (count_one w) hm ⟨v,hv,an_swap w ve⟩ xm
  have nm := op_pow_positive w em
  obtain ⟨b,hb,mx⟩ := cd_mul w hm hx
  obtain ⟨j,be⟩ := law.reversible.toProbeSum.total b e
  have start : OPGridPoint Q e o m o o o :=
    ⟨rc_null am_refl,rc_null am_refl,⟨m,hm,nm,(zero m).1⟩,
      o,am_zero_right w (cd_axis w hm),(zero o).1⟩
  have point : OPGridPoint Q e o m j x e := ⟨hx,count_one w,em,b,mx,be⟩
  refine ⟨b,j,mx,be,?_,o,o,x,e,x,e,a,e,start,point,hx,count_one w,
    .inl (zero x).1,.inl (zero e).1,xx,am_one_left,ae⟩
  obtain ⟨i,xe⟩ := law.reversible.toProbeSum.total x e
  obtain ⟨r,hr,nr,xr⟩ := xm
  obtain ⟨s,hs,se⟩ := (rc_cases hr).resolve_left nr
  have im : Within Q e o i m := ⟨s,hs,bezout_translate w (an_swap w se) xe xr⟩
  obtain ⟨t,_,mi⟩ := cd_mul w hm (rc_succ hx xe)
  have bm := ag_distrib w xe mx (am_one_right w (cd_axis w hm)) mi
  obtain ⟨d,hd,nd,ed⟩ := em
  have jt : Smaller Q e o j t := ⟨d,hd,nd,bezout_translate w ed be bm⟩
  exact (op_bound w (count_mul w hm hm mm) (rc_succ hb be)).resolve_left
    (fun lj => read_no_back w jt (within_trans w (op_within_mul w hm im mi mm) lj))

/-- Every larger grid contains the return at a positive input. -/
theorem op_cell_prior (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xm : Smaller Q e o x m)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) : CountDvd Q e o n W := by
  obtain ⟨b,j,mx,be,jl,dist⟩ := op_cell_prior_point w hm mm hx nx xm xx ae
  have hb := count_mul w hm hx mx
  exact op_cell_prior_hit w hm run (rc_succ hb be) (roc_live w hb be) jl dist

#print axioms op_cell_prior_hit
#print axioms op_cell_prior_point
#print axioms op_cell_prior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
