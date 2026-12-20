import ThermalSecantInterval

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

/-- The endpoint tests hold even when the secant was computed
    from other points and representatives of the same shells. -/
theorem thermal_secant_sides (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h t d c j) (hj : am_mul Q e o h j R) :
    (∀ H a, ShellSecant Q e o K L Y B h H a → ro_less Q e o R a) ∧
    (∀ H a, ShellSecant Q e o K L Y B H h a → ro_less Q e o a R) := by
  constructor
  · intro H a sec
    obtain ⟨y,s,A,b,i,z,T,E,C,J,q,p,v,g,first,last,read,endpt,lt,qv,wt,va⟩ := sec
    obtain ⟨_,_,_,ji,_⟩ := thermal_density_same w k' l' row first am_refl
    obtain ⟨S,HJ,_⟩ := am_total w (am_star_axis w (ro_self w (compact_positive w last.1).1)) J
    exact (thermal_secant_interval w k' l' two three eu sy rb first last read endpt lt qv wt va
      (am_move w hj am_refl ji am_refl) HJ).1
  intro H a sec
  obtain ⟨z,T,E,C,J,y,s,A,b,i,q,p,v,g,first,last,read,endpt,lt,qv,wt,va⟩ := sec
  obtain ⟨_,_,_,ji,_⟩ := thermal_density_same w k' l' row last am_refl
  obtain ⟨S,HJ,_⟩ := am_total w (am_star_axis w (ro_self w (compact_positive w first.1).1)) J
  exact (thermal_secant_interval w k' l' two three eu sy rb first last read endpt lt qv wt va
    HJ (am_move w hj am_refl ji am_refl)).2

#print axioms thermal_secant_sides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
