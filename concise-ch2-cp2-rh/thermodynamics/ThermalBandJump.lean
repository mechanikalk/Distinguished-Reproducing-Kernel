import ThermalCoupledJump
import ThermalRetainedContact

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

/-- A positive continuation contains the whole first observation,
    since it retains the initial rows before its last step. -/
theorem thermal_next_inside (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {E' F' : X → Prop} (top : RadiusPeak Q e o E' x m)
    (later : RadiusPeak Q e o F' y n)
    (run : RetentionAfter Q e o K L E' j F') (nj : ¬ SameRow Q j o) :
    ∃ d t h c, K x x d ∧ F' d ∧ ap_value Q e o d d t ∧
      IntrinsicSum Q e m h ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
      am_mul Q e o d d t ∧ RadialLe Q e o t n := by
  rcases thermal_retention_cases run with base|⟨_,R',prev,_,step⟩
  · exact False.elim (nj base.1)
  have keep := (thermal_retention_growth w k' l' top prev).1
  obtain ⟨d,t,h,c,xd,_,em,hh,hc,dd,_,_,high,_⟩ := thermal_retained_peak w k' l' top
  have inside := (step d).mp (thermal_retention_map Q e o K L keep d high.1)
  exact ⟨d,t,h,c,xd,inside,high.2.1,em,hh,hc,dd,later.2.2 d t inside high.2.1⟩

/-- The direct upper endpoint is already below the later peak's
    squared radius, for every positive number of further observations. -/
theorem thermal_band_jump (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    {E' F' : X → Prop} (top : RadiusPeak Q e o E' x m)
    (later : RadiusPeak Q e o F' y n)
    (run : RetentionAfter Q e o K L E' j F') (nj : ¬ SameRow Q j o)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mp : am_mul Q e o m p e)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (aa : IntrinsicSum Q A A u) :
    ∃ d, K x x d ∧ F' d ∧ ro_less Q e o u d ∧ ro_less Q e o d n := by
  obtain ⟨d,t,h,c,xd,member,_,em,hh,hc,dd,le⟩ := thermal_next_inside w k' l' top later run nj
  obtain ⟨ma,ab,_,ba⟩ := thermal_coupled_size w two three pt ps pair
  obtain ⟨ud,dt⟩ := thermal_coupled_jump w two cm nm mp ma ab ba aa em hh hc dd
  exact ⟨d,xd,member,ud,thermal_strict_weak w dt le⟩

#print axioms thermal_next_inside
#print axioms thermal_band_jump
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
