import RHGaugeHamiltonIdentity
import RHNorm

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

variable {sign : Bool}
variable {U V W Z : X × X}
variable {A : (X × X) → (X × X) → Prop}

/-- The ball generator A(a,x) = (〈x,e〉, a e), where e in the
    tangent chart is the first unit axis. -/
def GaugeHamiltonBoost (Q : X → X → Prop) (e o : X) (U V : X × X) :=
  ap_value Q e o U.2 e V.1 ∧ am_mul Q e o U.1 e V.2

theorem gauge_hamilton_boost (w : rw_marked Q e o f M D P) :
    hs_defined Q e (GaugeHamiltonBoost Q e o) ∧
    (∀ U V, GaugeHamiltonBoost Q e o U V → Aligned Q e V.1) ∧
    GaugeSkew Q e o false (GaugeHamiltonBoost Q e o) := by
  refine ⟨?_,fun _ _ h => h.1.1,?_⟩
  · intro U ru
    obtain ⟨a,xe,_⟩ := ap_total w U.2 e
    exact ⟨(a,U.1),xe,am_one_right w ru⟩
  intro U V W Z a b av aw vw uz
  obtain ⟨i,m,n,p,wi,vi,vy,np,mp⟩ := vw
  obtain ⟨j,q,r,s,zj,uj,xz,rs,qs⟩ := uz
  have rm := ap_unique w xz (ah_right w av.1 wi aw.2 vi)
  have nq := ap_unique w vy (ap_linear w (ap_swap w aw.1 zj) av.2 uj)
  have ms := (ag_rows w rm am_refl am_refl).mp rs
  have qp := (ag_rows w nq am_refl am_refl).mp np
  exact raq_neg_add w ms (an_swap w qp) mp (an_swap w qs)

theorem gauge_hamilton_origin (w : rw_marked Q e o f M D P) (u : X) :
    FirstResponse Q e o false o o u u := by
  have base := (radial_origin w false o).1
  obtain ⟨a,h⟩ := signed_total w false o u
  have uo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) u).2
  exact (response_iff w).mpr ⟨fun g => am_one_live w (hs_unique w base g),
    e,u,base,⟨a,o,h,am_zero_right w (signed_axis w h),uo⟩,am_one_left⟩

/-- At the ball origin the boost gives u = e. On j = i e the
    contracted form is 2 and the derivative of the moment is −2. -/
theorem gauge_hamilton_ball (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    ∃ m p v, GaugeHamiltonJet Q e o false i (GaugeHamiltonBoost Q e o) o e i m p ∧
      GaugeMoment Q e o false i (GaugeHamiltonBoost Q e o) (e,o) m ∧
      PolarConnectionOmega Q e o false o e i i v ∧ IntrinsicSum Q e e v ∧
      IntrinsicSum Q v p o ∧ ¬ SameRow Q v p := by
  have ri := turn_axis w hi
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have av : GaugeHamiltonBoost Q e o (e,o) (o,e) := ⟨ap_zero w e,am_one_left⟩
  have aw : GaugeHamiltonBoost Q e o (o,i) (i,o) := ⟨ap_scalar w ri,am_zero_left⟩
  have field : GaugeHamiltonField Q e o o (o,e) e := ⟨o,am_zero_left,(zero e).1⟩
  obtain ⟨m,p,jet⟩ := gauge_hamilton_build w hi (radial_origin w false o).1
    (ro_unit w) av aw ri field
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  obtain ⟨neg,inv⟩ := turn_star w hi ij
  obtain ⟨d,jj⟩ := (an_group w).reversible.toProbeSum.total j j
  have sum := az_rotate w neg jj (zero j).1
  obtain ⟨v,id',_⟩ := am_total w ri d
  have ee := ag_distrib w jj inv inv id'
  have gu : TangentPair Q e o false o o e i j :=
    ⟨e,gauge_hamilton_origin w e,ap_swap w (ap_scalar w ri) ij⟩
  have gj : TangentPair Q e o false o o i e i :=
    ⟨i,gauge_hamilton_origin w i,ap_scalar w ri⟩
  have omega : PolarConnectionOmega Q e o false o e i i v := ⟨j,i,d,hi,gu,gj,sum,id'⟩
  have sk := (gauge_hamilton_boost w).2.2
  exact ⟨m,p,v,jet,gauge_hamilton_moment w jet,omega,ee,gauge_hamilton_identity w sk jet omega,
    fun eq => ri_two_live w ee ((gauge_hamilton_ball_iff w sk jet omega).mp eq)⟩

#print axioms GaugeHamiltonBoost
#print axioms gauge_hamilton_boost
#print axioms gauge_hamilton_origin
#print axioms gauge_hamilton_ball
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
