import ThermalModeRadius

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

/-- A test on the two observed radii. No count, threshold or order
    between the two radii is specified here. -/
def ModesWithin (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s m T : X) : Prop :=
  ∃ x W p q A G N, ModeGeometry Q e o K L r s T x W p q A G N ∧
    RadialLe Q e o p m ∧ RadialLe Q e o q m

/-- The first squared radius and the ratio determine the same order
    for any two measured pairs. The origin is allowed. -/
theorem thermal_mode_radius_order (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (last : ModeGeometry Q e o K L r s S y z i j B H R) :
    (ro_less Q e o p i ↔ ro_less Q e o T S) ∧
    (SameRow Q p i ↔ SameRow Q T S) ∧
    (RadialLe Q e o p i ↔ RadialLe Q e o T S) := by
  obtain ⟨a,_,_,t,_,u,_,_,_,_,_,_,_,rt,_,_,ru,up,read,_⟩ := first
  obtain ⟨b,_,_,v,_,l,_,_,_,_,_,_,_,rs,_,_,rl,li,read',_⟩ := last
  have c : RadialCell Q e o x a p := ⟨u,t,ru.1,up,read⟩
  have c' : RadialCell Q e o y b i := ⟨l,v,rl.1,li,read'⟩
  obtain ⟨lt,eq⟩ := thermal_cell_order w c c'
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have order := lt.trans (ro_dilate w pr rt rs).symm
  have same := eq.trans (am_cancel w pr.2 rt rs).symm
  refine ⟨order,same,?_,?_⟩
  · rintro ⟨g,ng,pg⟩
    rcases ro_cases w g with gz|nz
    · exact thermal_le_same w (same.mp ((rc_add_zero w gz).mp pg))
    exact thermal_weak (order.mp ⟨g,⟨ng,nz⟩,pg⟩)
  rintro ⟨g,ng,tg⟩
  rcases ro_cases w g with gz|nz
  · exact thermal_le_same w (same.mpr ((rc_add_zero w gz).mp tg))
  exact thermal_weak (order.mpr ⟨g,⟨ng,nz⟩,tg⟩)

/-- A measured pair with first radius m realizes the greatest ratio
    fitting inside m. Conversely, a positive measured pair fits
    precisely when its ratio does not exceed this one. -/
theorem thermal_mode_maximum (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (pt : ro_positive Q e o T) (pm : SameRow Q p m) :
    ModesWithin Q e o K L r s m T ∧
    (∀ S, ModesWithin Q e o K L r s m S → RadialLe Q e o S T) ∧
    ∀ S y z i j B H R, ModeGeometry Q e o K L r s S y z i j B H R →
      ro_positive Q e o S →
      ((RadialLe Q e o i m ∧ RadialLe Q e o j m) ↔ RadialLe Q e o S T) ∧
      ((ro_less Q e o i m ∧ ro_less Q e o j m) ↔ ro_less Q e o S T) ∧
      (SameRow Q i m ↔ SameRow Q S T) := by
  have qp := (thermal_outer_mode w two three geo pt).2.1
  refine ⟨⟨x,W,p,q,A,G,N,geo,thermal_le_same w pm,
    thermal_weak (ro_lt_rows w qp am_refl pm)⟩,?_,?_⟩
  · rintro S ⟨y,z,i,j,B,H,R,other,le,_⟩
    exact (thermal_mode_radius_order w two other geo).2.2.mp
      (thermal_le_trans w le (thermal_le_same w (am_rev pm)))
  intro S y z i j B H R other ps
  obtain ⟨lt,eq,le⟩ := thermal_mode_radius_order w two other geo
  have ji := (thermal_outer_mode w two three other ps).2.1
  refine ⟨⟨fun h => le.mp (thermal_le_trans w h.1 (thermal_le_same w (am_rev pm))),?_⟩,
    ⟨fun h => lt.mp (ro_lt_rows w h.1 am_refl (am_rev pm)),?_⟩,
    ⟨fun h => eq.mp (am_trans h (am_rev pm)),fun h => am_trans (eq.mpr h) pm⟩⟩
  · intro st
    have im := thermal_le_trans w (le.mpr st) (thermal_le_same w pm)
    exact ⟨im,thermal_le_trans w (thermal_weak ji) im⟩
  intro st
  have im := ro_lt_rows w (lt.mpr st) am_refl pm
  exact ⟨im,ro_trans w ji im⟩

#print axioms ModesWithin
#print axioms thermal_mode_radius_order
#print axioms thermal_mode_maximum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
