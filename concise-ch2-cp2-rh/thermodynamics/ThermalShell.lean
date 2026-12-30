import RHZonalDensity
import RHShellRadius
import RHKernelDiagonal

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
variable {e o f a b c d h i j m q r t u x y : X}

/-- The shell difference is characterized equally by the cubic diagonal
    and by the measured quadrance after multiplication by the determinant.
    No division by the radius occurs, so the origin is included. -/
theorem thermal_balance (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x r) (base : IntrinsicSum Q e r h)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d)
    (hq : am_mul Q e o h q r) (dm : am_mul Q e o d m e) :
    ∃ j, am_mul Q e o c r j ∧ IntrinsicSum Q c j d ∧
      am_mul Q e o d q j ∧ am_mul Q e o m j q ∧
      ro_real_square Q e o j ∧ ro_less Q e o j d ∧
      (SameRow Q j o ↔ SameRow Q x o) ∧
      ∀ u, (IntrinsicSum Q c u d ↔ SameRow Q u j) ∧
        (am_mul Q e o m u q ↔ SameRow Q u j) := by
  have ph := ro_rise w (ro_diag w xx) (ro_unit w) (an_swap w base)
  have pc := ro_times w ph ph hh
  have pm := inverse_positive w (ro_times w ph pc hc) dm
  have rc := am_closed w hh (ad_axis w hh)
  obtain ⟨j,cr,_⟩ := am_total w rc r
  have ch := aq_comm w hc rc
  have cj := ag_distrib w base (am_one_right w rc) cr ch
  have dq := am_compose w ch hq cr
  obtain ⟨a,ma,_⟩ := am_total w (ad_axis w (am_reverse w dm)) j
  have mj := am_move w ma am_refl am_refl (am_rev
    (am_assoc w (am_reverse w dm) dq am_one_left ma))
  refine ⟨j,cr,cj,dq,mj,ro_product w pc.1 (ro_diag w xx) cr,⟨c,pc,an_swap w cj⟩,?_,?_⟩
  · exact (am_zero w cr).trans (Iff.trans
      ⟨fun z => z.resolve_left pc.2, Or.inr⟩ (ah_anisotropic w xx))
  intro u
  exact ⟨⟨fun cu => (an_group w).cancel cu cj am_refl,
            fun uj => (ag_rows w am_refl uj am_refl).mpr cj⟩,
         ⟨fun mu => (am_cancel w pm.2 mu mj).mpr am_refl,
            fun uj => am_move w mj am_refl (am_rev uj) am_refl⟩⟩

/-- Realize the compact quadrance as a squared radius on the open ball.
    The partner there has exactly the original diagonal, measured also
    by its forward determinant. No identification of point names is used. -/
theorem thermal_partner (w : rw_marked Q e o f M D P)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sq : ro_real_square Q e o q) (pt : ro_positive Q e o t)
    (qt : IntrinsicSum Q q t e) (tm : hs_cube Q e o t m) (dm : am_mul Q e o d m e) :
    ∃ y, rball Q e o y ∧ ap_value Q e o y y q ∧ hs_pair Q e o false e y e y t ∧
      L y y d ∧ PlaneDet Q e o f (ChartMetric Q e o false y y) d := by
  obtain ⟨y,star,yy⟩ := sq
  have pair := norm_pair_axis w (p:=y) (n:=q) ⟨y,star,yy⟩
  have minus := (shell_equations (p:=e) w pair).2.mpr (an_swap w qt)
  have md := am_reverse w dm
  exact ⟨y,(hs_ball w minus).mpr pt,pair,minus,
    (l' _ _ _).mpr ((hs_partner w).mpr ⟨t,m,minus,tm,.inr md⟩),
    (metric_det w minus tm).mpr md⟩

/-- If x is the actual compact output at a, its squared norm r is
    at least one, with equality precisely on the origin row of a. -/
theorem thermal_output (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (aa : K a a x) (xx : ap_value Q e o x x r) :
    ∃ v, IntrinsicSum Q e v r ∧ ro_real_square Q e o v ∧
      (SameRow Q v o ↔ SameRow Q a o) := by
  obtain ⟨h,plus,hx⟩ := (hs_compact w).mp ((k' _ _ _).mp aa)
  obtain ⟨s,pair,_⟩ := ap_total w a a
  have es := (shell_equations (m:=o) w pair).1.mp plus
  have ph := compact_positive w plus
  have px := cube_positive w hx ph
  have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  obtain ⟨b,eb,nb,bz⟩ := cube_loss w (ro_unit w).1 ph one hx es (ro_diag w pair)
  obtain ⟨u,xu,_⟩ := am_total w (cube_input w hx).2 x
  have norm := norm_pair_axis w (p:=x) ⟨x,ro_self w px.1,xu⟩
  have xr := am_move w xu am_refl am_refl (ap_unique w norm xx)
  obtain ⟨v,ev,nv,vz⟩ := product_loss w (ro_unit w).1 px am_one_left xr eb eb nb nb (fun z => z)
  exact ⟨v,ev,nv,vz.trans (bz.trans (ah_anisotropic w pair))⟩

/-- The same excess over one controls q − t and J − h². Multiplying
    by any positive recovered scalar keeps the equality case. -/
theorem thermal_excess (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (br : am_mul Q e o b r j)
    (ev : IntrinsicSum Q e u r) (nv : ro_real_square Q e o u)
    (vz : SameRow Q u o ↔ SameRow Q a o) :
    (∃ i, IntrinsicSum Q b i j ∧ ro_real_square Q e o i) ∧
      (SameRow Q b j ↔ SameRow Q a o) := by
  obtain ⟨i,bi,_⟩ := am_total w (ad_axis w br) u
  have add := ag_distrib w ev (am_one_right w (ad_axis w br)) bi br
  refine ⟨⟨i,add,ro_product w pb.1 nv bi⟩,?_,?_⟩
  · intro eq
    have iz := (an_group w).cancel add
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).2 (am_rev eq)
    exact vz.mp (((am_zero w bi).mp iz).resolve_left pb.2)
  intro az
  exact (rc_add_zero w ((am_zero w bi).mpr (.inr (vz.mpr az)))).mp add

#print axioms thermal_balance
#print axioms thermal_partner
#print axioms thermal_output
#print axioms thermal_excess
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
