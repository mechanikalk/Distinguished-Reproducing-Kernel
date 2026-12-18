import RHAnchorReturn
import RHMetricDomain
import RHCalibrationMove
import RHRepeatMirror

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}

/-- Keep the first reading fixed and find a point that sees the given
    normal. If y is silent there, adjusting k along y preserves its norm
    reading against k, which is live. -/
theorem row_pivot (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (na : ¬ SameRow Q a o)
    (kk : ap_value Q e o k k c) (nc : ¬ SameRow Q c o) :
    ∃ p d, ap_value Q e o x p a ∧ ap_value Q e o k p d ∧ ¬ SameRow Q d o := by
  obtain ⟨r,ky,_⟩ := ap_total w k y
  rcases ro_cases w r with blank|live
  · have yk := ap_swap w (ap_compat w ky am_refl am_refl blank) am_star_zero
    obtain ⟨b,_,ab,ba,_⟩ := am_star_total w xy.1
    have nb := fun z => na (am_star_congr w ba am_star_zero z)
    obtain ⟨t,h,p,ty,kh,px⟩ := calibration_adjust w (ap_swap w xy ab).1 (ap_swap w xy ab) nb k
    have hk := ap_linear w yk ty (am_zero_right w (ad_axis w ty))
    have pk := ap_add w kk hk kh (((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2)
    exact ⟨p,c,ap_swap w px ba,ap_swap w pk (ah_symmetric w kk kk),nc⟩
  exact ⟨y,r,xy,ky,live⟩

/-- Interpolate two arbitrary pair readings. The two end values need
    not coincide, which matters when cubing merges different inputs. -/
theorem row_interpolate (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b) :
    ∃ p q, ap_value Q e o x p a ∧ ap_value Q e o q p a ∧ ap_value Q e o q v b := by
  rcases ro_cases w a with blank|live
  · have silent (i : X) := ap_compat w (ap_null w (ra_origin w) i) am_refl am_refl (am_rev blank)
    exact ⟨o,u,silent x,silent u,uv⟩
  obtain ⟨k,c,kv,kk,nc⟩ := normal_direction w v
  obtain ⟨p,d,xp,kp,nd⟩ := row_pivot w xy live kk nc
  obtain ⟨t,h,q,tk,uh,qp⟩ := calibration_adjust w xy.1 kp nd u
  have hv := ap_linear w kv tk (am_zero_right w (ad_axis w tk))
  exact ⟨p,q,xp,qp,ap_add w uv hv uh (((an_group w).reversible.toProbeSum.zero (ra_origin w) b).2)⟩

#print axioms row_pivot
#print axioms row_interpolate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
