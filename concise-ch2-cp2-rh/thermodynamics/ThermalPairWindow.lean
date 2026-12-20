import ThermalCellReturn
import ThermalDifference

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

/-- The product of the squared radii of two matched shells
    exceeds both squared lengths used in the inverse shifts. -/
theorem thermal_pair_window (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (high : ro_less Q e o r s)
    (half : IntrinsicSum Q h h e) (mt : IntrinsicSum Q m t e)
    (pt : ro_positive Q e o t) (ts : am_mul Q e o t s m)
    (sq : ro_real_square Q e o a)
    (aa : IntrinsicSum Q a a i) (ii : IntrinsicSum Q i i e)
    (bb : IntrinsicSum Q b b j) (jb : IntrinsicSum Q j b e) :
    ¬ SameRow Q a o ∧ ¬ SameRow Q b o ∧
    ∃ B, am_mul Q e o h m B ∧ ro_less Q e o a B ∧ ro_less Q e o b B := by
  have add := (an_group w).reversible.toProbeSum.total
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ar := am_star_axis w (ro_self w pr.1)
  obtain ⟨k,rk⟩ := add r e
  have pk := ro_rise w pr.1 (ro_unit w) rk
  have ak := am_star_axis w (ro_self w pk.1)
  have timesThree : ∀ {x y z}, IntrinsicSum Q x x y → IntrinsicSum Q y x z →
      am_mul Q e o k x z := by
    intro x y z xx yx
    obtain ⟨l,kl,_⟩ := am_total w ak x
    exact am_move w kl am_refl am_refl ((an_group w).single
      (ad_right w (an_group w) rk ((ri_double w two).mpr xx) am_one_left kl) yx)
  have kb := timesThree bb jb
  have ra := (ri_double w two).mpr aa
  have ri := (ri_double w two).mpr ii
  have ni := (inverse_positive w pr ri).2
  have na : ¬ SameRow Q a o := fun ao => ni ((am_zero w ra).mpr (.inr ao))
  obtain ⟨l,ia⟩ := add i a
  have ab := (ro_dilate w pk (timesThree aa ia) kb).mpr
    ⟨a,⟨sq,na⟩,defect_assoc w ia aa ii⟩
  obtain ⟨B,hm,_⟩ := am_total w (ad_axis w (am_reverse w ((ri_double w two).mpr half))) m
  have BB := ad_right w (an_group w) half hm hm am_one_left
  obtain ⟨c,rt,_⟩ := am_total w ar t
  have tb := (ro_dilate w pr rt ((ri_double w two).mpr BB)).mpr
    ((ro_dilate w pt (aq_comm w rt (am_star_axis w (ro_self w pt.1))) ts).mp high)
  obtain ⟨d,mb⟩ := add m B
  have lt := (ro_dilate w pk kb (timesThree BB mb)).mpr ((thermal_translate w mt mb).mp tb)
  exact ⟨na,(inverse_positive w pk kb).2,B,hm,ro_trans w ab lt,lt⟩

#print axioms thermal_pair_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
