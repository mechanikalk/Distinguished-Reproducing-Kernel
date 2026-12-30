import ThermalWindowPair
import ThermalWindowCell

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

/-- Express the calibrated reading Y in counts. On this cell the
    observed rate s multiplies both Y and the gap d. The same
    cancellation applies to the other rate on the second cell. -/
theorem thermal_window_scale (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (ps : ro_positive Q e o s)
    (uk : am_mul Q e o u k d) (sd : am_mul Q e o s d q)
    (sy : am_mul Q e o s Y m) (ua : am_mul Q e o u a q) (mb : am_mul Q e o m b a)
    (pb : ro_positive Q e o b) :
    am_mul Q e o b Y k := by
  obtain ⟨_,sk,_⟩ := am_total w (ad_axis w sd) k
  have sa := am_move w sk am_refl am_refl
    ((am_cancel w pu.2 (raq_cross w sk uk sd) ua).mpr am_refl)
  have bm := aq_comm w mb (am_star_axis w (ro_self w pb.1))
  obtain ⟨_,yb,_⟩ := am_total w (ad_axis w bm) Y
  exact am_move w yb am_refl am_refl
    ((am_cancel w ps.2 (raq_cross w yb sy bm) sa).mpr am_refl)

/-- Actual steps in the spread window give one denominator for
    both measurements, the form diagonal and the calibrated total. -/
theorem thermal_window_channel (w : rw_marked Q e o f M D P)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u)
    (cg : rc_count Q e o g) (ug : am_mul Q e o u g e)
    (cell : RadialCell Q e o h q m) (rq : SpanReach Q e o v q)
    (ps : ro_positive Q e o s) (sy : am_mul Q e o s Y m)
    (pd : ro_positive Q e o d) (uk : am_mul Q e o u k d) (sd : am_mul Q e o s d q) :
    ∃ t b, IntrinsicSum Q q t e ∧ SpanReach Q e o v t ∧
      RankRange Q e o (WindowRank Q e o v u t) b ∧
      am_mul Q e o b h g ∧ am_mul Q e o b Y k := by
  obtain ⟨t,a,b,qt,_,rt,_,_,ua,cb,pb,ub,_,hb,mb⟩ :=
    thermal_window_cell w vu pu cg ug cell (ro_times w ps pd sd) rq
  exact ⟨t,b,qt,rt,⟨cb,pb,fun _ => thermal_window_rank w vu pu rt cb ub⟩,
    aq_comm w hb (am_star_axis w (ro_self w pb.1)),
    thermal_window_scale w pu ps uk sd sy ua mb pb⟩

#print axioms thermal_window_scale
#print axioms thermal_window_channel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
