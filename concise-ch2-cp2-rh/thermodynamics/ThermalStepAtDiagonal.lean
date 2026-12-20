import ThermalDensityOrder
import ThermalMeasuredPool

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

/-- A measurement at the origin depends only on the compact diagonal.
    Its label is preserved even when the two inputs have different rows. -/
theorem thermal_amplitude_at_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (xd : K x x d) (yi : K y y i) (di : SameRow Q d i)
    (amp : Amplitude Q e o K x o p) : Amplitude Q e o K y o p := by
  obtain ⟨u,v,t,c,⟨a,xa,pu,uu⟩,vo,uv,xc,pt⟩ := amp
  have single := (compact_entries w k').2.1
  have xo := (k' x o e).mpr (ac_unit w (ap_null w (ra_origin w) x)).1
  have yo := (k' y o e).mpr (ac_unit w (ap_null w (ra_origin w) y)).1
  have ai := am_trans (single _ _ _ _ xa xd) di
  exact ⟨u,v,t,e,⟨i,yi,pu,am_move w uu am_refl am_refl ai⟩,vo,uv,yo,
    am_move w pt am_refl am_refl (single _ _ _ _ xc xo)⟩

/-- Replace the original input by any point with the same diagonal,
    keeping the repeated point and all three weighted readings. -/
theorem thermal_step_at_diagonal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xd : K x x d) (yi : K y y i) (di : SameRow Q d i)
    (step : WeightedStep Q e o K L a b x z q R S V) :
    WeightedStep Q e o K L a b y z q R S V := by
  obtain ⟨h,t,D',c,j,H,T,E,C,J,p,u,v,rx,rz,px,uz,qt,hb,tb,db,cb,pb,pa,ve,vc,vj⟩ := step
  obtain ⟨k,s,l,n,ry,kk,kl,_⟩ := thermal_probe w k' l' yi
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' rx
  have eq := am_trans ((compact_entries w k').2.1 _ _ _ _ rx.2.2.1 xd) di
  have hk := hs_real_cube w (ro_self w (compact_positive w rx.1).1)
    (ro_self w (compact_positive w ry.1).1)
    ⟨c,hh,am_move w hc am_refl am_refl eq⟩ ⟨l,kk,kl⟩
  obtain ⟨ts,_,cl,_⟩ := thermal_density_same w k' l' rx ry hk
  exact ⟨k,s,i,l,n,H,T,E,C,J,p,u,v,ry,rz,thermal_amplitude_at_diagonal w k' xd yi di px,uz,qt,
    rpow_move w hb hk am_refl am_refl,rpow_move w tb ts am_refl am_refl,
    rpow_move w db eq am_refl am_refl,rpow_move w cb cl am_refl am_refl,pb,pa,ve,vc,vj⟩

#print axioms thermal_amplitude_at_diagonal
#print axioms thermal_step_at_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
