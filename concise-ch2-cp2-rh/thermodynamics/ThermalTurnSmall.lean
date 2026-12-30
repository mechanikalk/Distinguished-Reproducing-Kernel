import ThermalTurnWindow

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

/-- On the small branch the same recovered count amplifies the
    excess of the trace and dominates the squared norm of 1 + z. -/
theorem thermal_turn_small (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (nn : am_mul Q e o n n j) (jj : IntrinsicSum Q j j k)
    (pn : ro_real_square Q e o n) (low : RadialLe Q e o k e)
    (uu : ap_value Q e o u u n) (uc : am_mul Q e o u u c) (cube : hs_cube Q e o c z)
    (base : IntrinsicSum Q e z a) :
    ∃ b t g B v m, am_star Q e o a b ∧ IntrinsicSum Q a b t ∧
      IntrinsicSum Q e g t ∧ ro_positive Q e o g ∧ rc_count Q e o B ∧
      am_mul Q e o B g v ∧ RadialLe Q e o e v ∧ ap_value Q e o a a m ∧
      RadialLe Q e o m B := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨B,four⟩ := add r r
  have rr := (ri_double w two).mpr four
  have cr := rc_succ (count_one w) two
  obtain ⟨y,h,H,V,zy,zh,Bh,HH,he,low'⟩ := thermal_turn_norm w two rr nn jj pn low uu uc cube
  obtain ⟨s,zs⟩ := add z y
  obtain ⟨g,es⟩ := add e s
  obtain ⟨b,back⟩ := add e y
  obtain ⟨t,at'⟩ := add a b
  have ab := ap_star_add w (ro_self w (ro_unit w).1) zy base back
  obtain ⟨m,am,_⟩ := am_total w (am_star_axis w ab) b
  have eg := az_rotate w two es (raq_medial w base back two zs at')
  obtain ⟨v,pg,bg,ev⟩ := thermal_turn_lower w two rr zy zh Bh HH low' zs es
  exact ⟨b,t,g,B,v,m,ab,at',eg,pg,count_add w cr cr four,bg,ev,
    hs_pair_product w (am_star_rev w ab) am,thermal_turn_upper w two four zy zh he base back am⟩

#print axioms thermal_turn_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
