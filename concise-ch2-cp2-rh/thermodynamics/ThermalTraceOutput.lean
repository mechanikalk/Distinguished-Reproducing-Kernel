import ThermalTraceShift
import ThermalTraceWindow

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
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A trace strictly above the unit, with sufficient joint
    radius, forces the cube to occur on one matched sphere.
    Both partner inputs come from the same compact diagonal. -/
theorem thermal_trace_output (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (ux : U' x) (xx : ap_value Q e o x x r)
    (aa : ap_value Q e o a a n) (star : am_star Q e o a b)
    (tr : IntrinsicSum Q a b t) (gap : IntrinsicSum Q e g t) (pg : ro_positive Q e o g)
    (rg : am_mul Q e o r g j) (nn : IntrinsicSum Q n n i) (lt : ro_less Q e o i j)
    (cube : hs_cube Q e o a z) :
    ∃ u v, MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v z := by
  obtain ⟨pn,p,q,_,rp,pp,nq,gl,emit⟩ := thermal_trace_shift w lp aa star tr gap pg cube
  obtain ⟨u,m,_,uu,mv,pv,vr,sphere⟩ := thermal_pair_sphere w kc lp ux xx
  obtain ⟨pm,_,mm,inside⟩ := thermal_trace_window w pn pg rg nn lt nq gl mv pv vr
  have pair : ∃ v, ap_value Q e o v v m ∧ ap_value Q e o u v p := by
    rcases ro_cases w q with zero|live
    · obtain ⟨v,⟨_,_,vv,uv⟩,_⟩ := frame_complete w uu pm.2
      exact ⟨v,vv,ap_compat w uv am_refl am_refl (am_rev ((ah_anisotropic w pp).mp zero))⟩
    exact thermal_pair_interpolate w ee uu pp live rp inside mm
  obtain ⟨v,vv,uv⟩ := pair
  exact ⟨u,v,sphere u uu,sphere v vv,emit u v uv⟩

#print axioms thermal_trace_output
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
