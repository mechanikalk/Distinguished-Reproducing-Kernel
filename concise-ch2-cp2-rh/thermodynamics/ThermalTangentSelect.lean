import ThermalTangentSupport
import ThermalRatioRange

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

/-- Every wrong slope fails on an actual ordered pair. The smaller
    trials fail on an incoming reading, the larger ones on an
    outgoing reading. No restriction is made on the trial row. -/
theorem thermal_tangent_iff (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (four : am_mul Q e o r r c)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N) (pt : ro_positive Q e o T) :
    ∀ v, EntropyTangent Q e o K L r s c p q A G v ↔ SameRow Q v T := by
  obtain ⟨below,above⟩ := thermal_ratio_interior w kc lp two three geo pt
  intro v
  refine ⟨?_,thermal_tangent_support w kc lp two three four geo pt⟩
  intro trial
  obtain ⟨_,_,_,_,_,_,_,_,low,ps,_,st⟩ := below o ro_zero ((ro_pos_iff w).mp pt)
  have pv := thermal_tangent_live w kc lp two three four geo pt low ps st trial
  rcases ro_total w (ro_self w pv.1) (ro_self w pt.1) with eq|vt|tv
  · exact eq
  · obtain ⟨S,y,z,i,j,B,H,R,other,pos,vs,lt⟩ := below v pv.1 vt
    obtain ⟨_,_,_,_,_,_,J,l,u,_,_,_,_,_,_,_,_,_,chord,_,pu,_,su,_⟩ :=
      thermal_chord_read w kc lp two three four geo other pt pos lt
    obtain ⟨b,vu,jb⟩ := trial.1 S y z i j B H R J l u other pos
      ((thermal_mode_radius_order w two other geo).1.mpr lt) chord
    have ru := am_star_axis w (ro_self w pu.1)
    have bj := (ro_dilate w pu (aq_comm w vu ru) (aq_comm w su ru)).mp vs
    exact False.elim (ro_strict w (thermal_le_lt w jb bj) am_refl)
  obtain ⟨S,y,z,i,j,B,H,R,other,pos,lt,sv⟩ := above v tv
  obtain ⟨_,_,_,_,_,_,J,l,u,_,_,_,_,_,_,_,_,_,chord,pl,_,sl,_,_⟩ :=
    thermal_chord_read w kc lp two three four other geo pos pt lt
  obtain ⟨a,vl,aj⟩ := trial.2 S y z i j B H R J l u other pos
    ((thermal_mode_radius_order w two geo other).1.mpr lt) chord
  have rl := am_star_axis w (ro_self w pl.1)
  have ja := (ro_dilate w pl (aq_comm w sl rl) (aq_comm w vl rl)).mp sv
  exact False.elim (ro_strict w (thermal_le_lt w aj ja) am_refl)

#print axioms thermal_tangent_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
