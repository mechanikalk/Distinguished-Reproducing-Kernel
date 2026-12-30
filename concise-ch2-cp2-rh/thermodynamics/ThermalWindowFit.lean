import ThermalWindowJoin
import ThermalModeCuts
import ThermalMassRadii
import ThermalSpanDifference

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

/-- Read the fitted channels at any resolution admitting the two
    quadrances. The gap is found by taking their difference on the
    grid. Its rank need not be supplied. -/
theorem thermal_window_fit (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (six : am_mul Q e o s r i)
    (cA : rc_count Q e o j) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b l) (low : ro_less Q e o l j)
    (jt : am_mul Q e o j T b)
    (geo : ModeGeometry Q e o K L r s T h H m n A G N)
    (read : ModeReading Q e o K L j b Y B Z)
    (vu : IntrinsicSum Q v u e) (pu : ro_positive Q e o u)
    (cg : rc_count Q e o g) (ug : am_mul Q e o u g e)
    (tt : IntrinsicSum Q T T q) (rq : SpanReach Q e o v q) (ra : SpanReach Q e o v a)
    (pd : ro_positive Q e o d) (sd : am_mul Q e o s d q) (rd : am_mul Q e o r d a)
    (ad : IntrinsicSum Q a d q) :
    ∃ t z D W J, IntrinsicSum Q q t e ∧ IntrinsicSum Q a z e ∧
      SpanReach Q e o v t ∧ SpanReach Q e o v z ∧
      RankRange Q e o (RankPair Q e o (WindowRank Q e o v u t) (WindowRank Q e o v u z)) D ∧
      RankRange Q e o (RankPair Q e o (WindowRank Q e o v u e) (WindowRank Q e o v u e)) W ∧
      RankRange Q e o (RankPair Q e o (WindowRank Q e o v u d) (WindowRank Q e o v u d)) J ∧
      am_mul Q e o D N W ∧ am_mul Q e o D Z J := by
  obtain ⟨sy,rb,_⟩ := thermal_mass_radii w k' l' two three five six cA cb nb bb low jt geo read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,only,_,_,_,yb,_⟩ :=
    thermal_response w k' l' two three cA cb nb bb low
  obtain ⟨y,b',z⟩ := (only _ _ _).mp read
  have yz := am_move w yb (am_rev y) (am_rev b') (am_rev z)
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  obtain ⟨a',_,left,right,rq',sa'⟩ := thermal_mode_cuts w two geo tt
  have eq := (am_cancel w ps.2 sa' (raq_cross w rd sd rq')).mpr am_refl
  obtain ⟨en,nn,l',hl,al⟩ := (thermal_cell_iff w).mp right
  have cell := (thermal_cell_iff w).mpr ⟨en,nn,l',hl,(ag_rows w eq am_refl am_refl).mp al⟩
  have hh := (thermal_geometry_read w geo).2.2.2.2.1
  exact thermal_window_mode w vu pu cg ug left cell rq ra ps pr pd sd rd
    (thermal_span_gap w vu pu ra rq pd ad) sy rb hh yz

#print axioms thermal_window_fit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
