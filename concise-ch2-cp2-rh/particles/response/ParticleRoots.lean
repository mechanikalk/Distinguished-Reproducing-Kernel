import ParticleLinear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d g h k l u v x y z : X}

/-- If distinct multipliers agree on a vector, their nonzero
    difference annihilates that vector. -/
theorem particle_root_cancel (w : rw_marked Q e o f M D₀ P)
    (xy : ¬ SameRow Q x y) (xa : am_mul Q e o x a u) (ya : am_mul Q e o y a v)
    (uv : SameRow Q u v) : SameRow Q a o := by
  have law := an_group w
  obtain ⟨t,xt⟩ := law.reversible.onto x y
  have nt : ¬ SameRow Q t o := fun to' => xy ((rc_add_zero w to').mp xt)
  obtain ⟨p,ta,_⟩ := am_total w (az_diff_axis w (ad_axis w xa) (ad_axis w ya) xt) a
  have up := ad_right w law xt xa ta ya
  have po := law.cancel up ((rc_add_zero w am_refl).mpr uv) am_refl
  exact ((am_zero w ta).mp po).resolve_left nt

/-- After the constant term vanishes, a nonzero root of the
    parity expression satisfies b + x(c + xd) = 0. -/
theorem particle_root_reduce (w : rw_marked Q e o f M D₀ P)
    (ao : SameRow Q a o) (nx : ¬ SameRow Q x o)
    (root : RayValue Q e o x a b c d o) :
    ∃ u h k, am_mul Q e o x d u ∧ IntrinsicSum Q c u h ∧
      am_mul Q e o x h k ∧ IntrinsicSum Q b k o := by
  obtain ⟨t,r,s,g,j,l,xx,tc,td,ar,bs,xj,gl⟩ := root
  have law := an_group w
  have add := law.reversible.toProbeSum.total
  have mul := am_total w (ad_axis w xx)
  obtain ⟨p,xc,_⟩ := mul c
  obtain ⟨u,xd,_⟩ := mul d
  obtain ⟨_,xp',_⟩ := mul p
  obtain ⟨_,xu',_⟩ := mul u
  have xp := am_move w xp' am_refl am_refl (am_rev (am_assoc w xx xc tc xp'))
  have xu := am_move w xu' am_refl am_refl (am_rev (am_assoc w xx xd td xu'))
  have rg := (rc_add_zero w ao).mp (an_swap w ar)
  have rl := (ag_rows w rg am_refl am_refl).mpr gl
  obtain ⟨m,pj⟩ := add p j
  obtain ⟨_,xm,_⟩ := mul m
  have mo := ((am_zero w xm).mp (law.single (ag_distrib w pj xp xj xm) rl)).resolve_left nx
  have jp := an_swap w ((ag_rows w am_refl am_refl mo).mp pj)
  obtain ⟨h,cu⟩ := add c u
  obtain ⟨k,xh,_⟩ := mul h
  have sp := an_swap w (ag_distrib w cu xc xu xh)
  exact ⟨u,h,k,xd,cu,xh,az_rotate w bs sp jp⟩

/-- Compare x(c + xd) and y(c + yd) by adding the same cross
    term x(yd) = y(xd) to both. The common factor c + xd + yd
    must then vanish. -/
theorem particle_root_pair (w : rw_marked Q e o f M D₀ P)
    (xy : ¬ SameRow Q x y)
    (xd : am_mul Q e o x d u) (cu : IntrinsicSum Q c u h)
    (xh : am_mul Q e o x h k) (bk : IntrinsicSum Q b k o)
    (yd : am_mul Q e o y d v) (cv : IntrinsicSum Q c v g)
    (yg : am_mul Q e o y g l) (bl : IntrinsicSum Q b l o) :
    IntrinsicSum Q h v o := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨t,hv⟩ := law.reversible.toProbeSum.total h v
  have gu := an_swap w (raq_medial w (an_swap w cu) (zero v).1 (zero u).2 cv hv)
  obtain ⟨_,xv,_⟩ := am_total w (ad_axis w xd) v
  have yu := raq_cross w xd yd xv
  obtain ⟨_,xt,_⟩ := am_total w (ad_axis w xd) t
  obtain ⟨_,yt,_⟩ := am_total w (ad_axis w yd) t
  have left := ag_distrib w hv xh xv xt
  have right := ag_distrib w gu yg yu yt
  have same := law.single ((ag_rows w (an_unique w bk bl) am_refl am_refl).mp left) right
  exact (ag_rows w am_refl am_refl (particle_root_cancel w xy xt yt same)).mp hv

/-- Vanishing at the origin and three distinct nonzero radii
    forces each coefficient row to vanish, including for values
    outside the scalar axis. -/
theorem particle_roots (w : rw_marked Q e o f M D₀ P)
    (nx : ¬ SameRow Q x o) (ny : ¬ SameRow Q y o) (nz : ¬ SameRow Q z o)
    (xy : ¬ SameRow Q x y) (xz : ¬ SameRow Q x z) (yz : ¬ SameRow Q y z)
    (zero : RayValue Q e o o a b c d o) (first : RayValue Q e o x a b c d o)
    (second : RayValue Q e o y a b c d o) (last : RayValue Q e o z a b c d o) :
    SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o ∧ SameRow Q d o := by
  obtain ⟨_,_,_,_,_,_,oo,tc,_,ar,_,oj,gl⟩ := zero
  have ro' := (am_zero w tc).mpr (.inl ((am_zero w oo).mpr (.inl am_refl)))
  have lo := (am_zero w oj).mpr (.inl am_refl)
  have ao := am_trans ((rc_add_zero w ro').mp ar) ((rc_add_zero w lo).mp gl)
  obtain ⟨u,h,k,xd,cu,xh,bk⟩ := particle_root_reduce w ao nx first
  obtain ⟨v,g,l,yd,cv,yg,bl⟩ := particle_root_reduce w ao ny second
  obtain ⟨r,s,t,zd,cr,zs,bt⟩ := particle_root_reduce w ao nz last
  have hv := particle_root_pair w xy xd cu xh bk yd cv yg bl
  have hr := particle_root_pair w xz xd cu xh bk zd cr zs bt
  have dz := particle_root_cancel w yz yd zd (an_unique w hv hr)
  have ho := (rc_add_zero w ((am_zero w yd).mpr (.inr dz))).mp hv
  have ch := (rc_add_zero w ((am_zero w xd).mpr (.inr dz))).mp cu
  have bo := (rc_add_zero w ((am_zero w xh).mpr (.inr ho))).mp bk
  exact ⟨ao,bo,am_trans ch ho,dz⟩

#print axioms particle_root_cancel
#print axioms particle_root_reduce
#print axioms particle_root_pair
#print axioms particle_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
