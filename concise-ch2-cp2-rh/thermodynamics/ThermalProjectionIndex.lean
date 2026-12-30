import ThermalShellProjection
import ThermalMeanOrderPair
import RHRound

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

/-- Number an ordered pair by the form diagonal times its first
    reading plus its second. Bounds and uniqueness are conclusions. -/
def ProjectionIndex (Q : X → X → Prop) (e o h a b i : X) : Prop :=
  ∃ p, am_mul Q e o h a p ∧ IntrinsicSum Q p b i

theorem thermal_index_below (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (ca : rc_count Q e o a) (cx : rc_count Q e o x)
    (ax : ro_less Q e o a x) (bh : ro_less Q e o b h)
    (tag : ProjectionIndex Q e o h a b i) (hx : am_mul Q e o h x t) :
    ro_less Q e o i t := by
  obtain ⟨p,ha,pb⟩ := tag
  obtain ⟨u,cu,nu,au⟩ := (roc_gap w ca cx).mp ax
  obtain ⟨v,cv,ve⟩ := (rc_cases cu).resolve_left nu
  obtain ⟨y,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨g,hv,_⟩ := am_total w (ad_axis w ha) v
  obtain ⟨z,hy,_⟩ := am_total w (ad_axis w ha) y
  have ph' := ag_distrib w ae ha (am_one_right w (ad_axis w ha)) hy
  have yv := an_swap w (az_rotate w ve (an_swap w ae) (an_swap w au))
  exact thermal_strict_weak w ((thermal_translate w pb ph').mp bh)
    ⟨g,ro_product w ph.1 (roc_nonnegative w cv) hv,ag_distrib w yv hy hv hx⟩

/-- Two indices agree precisely when both projection readings agree. -/
theorem thermal_index_same (w : rw_marked Q e o f M D P)
    (ph : ro_positive Q e o h) (ca : rc_count Q e o a) (cx : rc_count Q e o x)
    (nb : ro_real_square Q e o b) (ny : ro_real_square Q e o y)
    (bh : ro_less Q e o b h) (yh : ro_less Q e o y h)
    (left : ProjectionIndex Q e o h a b i) (right : ProjectionIndex Q e o h x y j) :
    SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y := by
  obtain ⟨p,ha,pb⟩ := left
  obtain ⟨q,hx,qy⟩ := right
  constructor
  · intro eq
    have ax : SameRow Q a x := by
      rcases ro_total w (rc_self w ca) (rc_self w cx) with same|lt|gt
      · exact same
      · have iq := thermal_index_below w ph ca cx lt bh ⟨p,ha,pb⟩ hx
        exact False.elim (ro_strict w (thermal_strict_weak w iq ⟨y,ny,qy⟩) eq)
      have jp := thermal_index_below w ph cx ca gt yh ⟨q,hx,qy⟩ ha
      exact False.elim (ro_strict w (thermal_strict_weak w jp ⟨b,nb,pb⟩) (am_rev eq))
    exact ⟨ax,(an_group w).cancel ((ag_rows w (am_congr w ha hx am_refl ax) am_refl eq).mp pb) qy am_refl⟩
  rintro ⟨ax,by'⟩
  exact (an_group w).single ((ag_rows w (am_congr w ha hx am_refl ax) by' am_refl).mp pb) qy

#print axioms ProjectionIndex
#print axioms thermal_index_below
#print axioms thermal_index_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
