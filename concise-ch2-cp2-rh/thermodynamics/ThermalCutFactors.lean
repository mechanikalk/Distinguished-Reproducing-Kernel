import ThermalNearStep
import ThermalMatch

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

/-- On any strict step the first multiplier crosses one at
    exactly the same count comparison as the amplitude and the
    metric. The other multiplier is strictly smaller. -/
theorem thermal_cut_factors (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (nx : ¬ SameRow Q x o) (step : WeightedStep Q e o K L a b x y q R S V) :
    ro_positive Q e o S ∧ ro_less Q e o S R ∧
    (SameRow Q R e ↔ SameRow Q a n) ∧ (ro_less Q e o e R ↔ ro_less Q e o a n) := by
  have sr := (thermal_step_order w k' l' nb step).2 nx
  obtain ⟨_,_,d,_,_,H,_,E,_,_,p,_,v,rx,row,px,_,_,_,_,db,_,_,pa,ve,vc,_⟩ := step
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' row
  have ph := compact_positive w row.1
  have pc := ro_times w ph ph hh
  have pE := ro_times w ph pc hc
  have ed := thermal_above w k' nx rx.2.2.1
  have pd := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ed)
  obtain ⟨pp,g,pg,gd⟩ := (thermal_amplitude w k' rx.2.2.1).2 p px
  have dg := am_reverse w gd
  have pe := (thermal_square_lt w pp pg).mpr
    ((ro_dilate w pd dg (am_one_right w (ad_axis w dg))).mpr ed)
  obtain ⟨m,_,gb,_⟩ := rpow_total w (ad_axis w gd) (rpow_count db)
  have me := (rpow_product w gd gb db).mp (rpow_unit w (rpow_count db))
  have eq := thermal_metric_compare w pp pe pg bn pa gb
  have em := aq_comm w me (rpow_axis w db)
  have ev := aq_comm w ve (rpow_axis w db)
  exact ⟨ro_times w (rpow_positive w pp pa) pc vc,sr,
    (am_cancel w pE.2 ev em).symm.trans eq.1,(ro_dilate w pE em ev).symm.trans eq.2.2⟩

/-- Both cases have the same weak lower comparison on every
    noncentral shell. -/
theorem thermal_cut_above (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (hot : SameRow Q a n ∨ ro_less Q e o a n)
    (nx : ¬ SameRow Q x o) (step : WeightedStep Q e o K L a b x y q R S V) :
    RadialLe Q e o e R := by
  obtain ⟨_,_,eq,lt⟩ := thermal_cut_factors w k' l' nb bn nx step
  rcases hot with an|an
  · exact thermal_le_same w (am_rev (eq.mpr an))
  exact thermal_weak (lt.mpr an)

#print axioms thermal_cut_factors
#print axioms thermal_cut_above
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
