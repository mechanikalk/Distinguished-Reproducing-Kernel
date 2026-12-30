import ThermalSubdivision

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

/-- Measure the two actual endpoints before applying an amplitude.
    The weight between them is positive and unique. -/
theorem thermal_peak_weight (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x m) (yy : ap_value Q e o y y n) (mn : ro_less Q e o m n) :
    ∃ r s u Y B h t d c j H T E C J A F A' F' g,
      IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q e u o ∧
      am_mul Q e o s Y u ∧ am_mul Q e o r B u ∧
      ShellRow Q e o K L x h t d c j ∧ ShellRow Q e o K L y H T E C J ∧
      StepLoss Q e o d c Y B A F ∧ StepLoss Q e o E C Y B A' F' ∧
      ro_positive Q e o g ∧ IntrinsicSum Q A g A' ∧ ShellWeight Q e o K L Y B h d j H g ∧
      ∀ v, ShellWeight Q e o K L Y B h d j H v ↔ SameRow Q v g := by
  obtain ⟨r,s,_,_,_,_,_,u,Y,B,two,three,_,_,_,_,_,_,_,_,_,eu,sy,rb,_⟩ :=
    thermal_raw_pair w k' l'
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨E,ke,_⟩ := (compact_entries w k').2.2 y
  obtain ⟨h,t,c,j,rx,_⟩ := thermal_probe w k' l' kd
  obtain ⟨H,T,C,J,ry,_⟩ := thermal_probe w k' l' ke
  obtain ⟨_,A,F,_,first,_⟩ := thermal_raw_shell w k' l' two three eu sy rb rx
  obtain ⟨_,A',F',_,last,_⟩ := thermal_raw_shell w k' l' two three eu sy rb ry
  have ex := (shell_equations (m:=o) w xx).1.mp rx.1
  have ey := (shell_equations (m:=o) w yy).1.mp ry.1
  obtain ⟨⟨g,pg,weight,unique⟩,test⟩ := thermal_weight_iff w k' l' two three eu sy rb rx ry
    first last ((thermal_translate w ex ey).mp mn)
  exact ⟨r,s,u,Y,B,h,t,d,c,j,H,T,E,C,J,A,F,A',F',g,two,three,eu,sy,rb,
    rx,ry,first,last,pg,(test g).mp weight,weight,unique⟩

#print axioms thermal_peak_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
