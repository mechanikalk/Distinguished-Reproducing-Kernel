import RHZonalFirst
import RHZonalUnique
import RHShift
import RHModes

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


/-- The first nonconstant coefficient reads the complete spectral
    parameter. The two copies of a come from adding the unit to itself. -/
theorem zonal_linear (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rl : Aligned Q e l) (path : ZCoeff Q e o l e a) :
    ∃ r, IntrinsicSum Q a a r ∧ IntrinsicSum Q l r o := by
  have g := an_group w
  obtain ⟨d,ee⟩ := g.reversible.toProbeSum.total e e
  have rd := an_sum_axis w am_unit am_unit ee
  obtain ⟨r,lr⟩ := g.reversible.onto l o
  have rr := az_diff_axis w rl (am_null w) lr
  obtain ⟨x,xd⟩ := ap_divide w rd rr (roc_live w (count_one w) ee)
  have dx := aq_comm w xd rd
  have rx := ad_axis w xd
  have step := zonal_linear_step w ee rx lr dx
  have eq := zcoeff_single w pin path (zcoeff_next (rc_null am_refl) rx zcoeff_first step)
  subst x
  exact ⟨r,ad_right w g ee am_one_left am_one_left dx,lr⟩

theorem zonal_coeff_real (w : rw_marked Q e o f M D P) (real : am_star Q e o l l)
    (path : ZCoeff Q e o l j a) : am_star Q e o a a := by
  refine path (fun _ a => am_star Q e o a a) am_star_one ?_
  rintro i k x y hi ry ih ⟨r,t,q,u,v,ik,kr,ir,lq,qx,prod,vy⟩
  have hk := rc_succ hi ik
  have hr := rc_succ hk kr
  have qt := ro_difference w real (rc_self w (count_mul w hi hr ir)) lq
  have uu := ac_star_product w qt ih qx qx
  have vv := rc_self w (count_mul w hk hr prod)
  have nv := aq_live w prod (roc_live w hi ik) (roc_live w hk kr)
  obtain ⟨b,_,yb,_⟩ := am_star_total w ry
  obtain ⟨p,vb,_⟩ := am_total w (ad_axis w vy) b
  have pu := am_star_congr w (ac_star_product w vv yb vy vb) uu am_refl
  exact am_star_move w yb am_refl ((am_cancel w nv vb vy).mpr pu)

theorem zonal_first_real (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rl : Aligned Q e l) (path : ZCoeff Q e o l e a) :
    am_star Q e o a a ↔ am_star Q e o l l := by
  obtain ⟨r,aa,lr⟩ := zonal_linear w pin rl path
  exact ⟨fun real => real_negative w rl lr (ap_star_add w real real aa aa),
    fun real => zonal_coeff_real w real path⟩

/-- The nonreal arithmetic parameter is never a terminating count band.
    If c=n(n+2), (s-(1-s))²=(n+1)² forces both possible roots to be real. -/
theorem zonal_label_real (w : rw_marked Q e o f M D P)
    (hc : Casimir Q e o s c) (hn : rc_count Q e o n) (label : ZLabel Q e o n c) :
    am_star Q e o s s := by
  obtain ⟨t,q,u,v,st,prod,neg,twice,four⟩ := hc
  have g := an_group w
  obtain ⟨m,nm⟩ := g.reversible.toProbeSum.total n e
  obtain ⟨z,cz⟩ := g.reversible.toProbeSum.total c e
  obtain ⟨d,td⟩ := g.reversible.onto t s
  have dd := shift_square w st prod neg twice four cz td
  have mm := zlabel_square w label nm cz
  have real := rc_self w (rc_succ hn nm)
  have rd : am_star Q e o d d := by
    rcases rr_square_split w dd mm with dm|opp
    · exact am_star_move w real (am_rev dm) (am_rev dm)
    exact real_negative w (ad_axis w dd) opp real
  obtain ⟨a,ss⟩ := g.reversible.toProbeSum.total s s
  have ea := an_swap w (az_rotate w (an_swap w td) (an_swap w st) ss)
  exact (real_double w (ad_axis w prod) ss).mp (ap_star_add w am_star_one rd ea ea)

theorem zonal_nontermination (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hc : Casimir Q e o s c) (nr : ¬ am_star Q e o s s) (path : ZCoeff Q e o c j a) :
    ¬ SameRow Q a o := by
  intro ao
  obtain ⟨n,hn,label⟩ := zcoeff_zero_label w pin path ao
  exact nr (zonal_label_real w hc hn label)

#print axioms zonal_linear
#print axioms zonal_coeff_real
#print axioms zonal_first_real
#print axioms zonal_label_real
#print axioms zonal_nontermination
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
