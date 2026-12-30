import ThermalSecantWidth
import ThermalBalance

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

/-- On any two strictly ordered measured shells the secant
    exists. The positive difference of quadrances fixes its scale. -/
theorem thermal_secant_exists (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h t d c j) (last : ShellRow Q e o K L z H T E C J)
    (lt : ro_less Q e o h H) :
    ∃ a, ro_positive Q e o a ∧ ShellSecant Q e o K L Y B h H a := by
  obtain ⟨q,read⟩ := row.2.1
  obtain ⟨p,endpt⟩ := last.2.1
  obtain ⟨v,pv,qv⟩ := thermal_secant_rise w row last read endpt lt
  obtain ⟨_,_,_,_,first,_⟩ := thermal_raw_shell w k' l' two three eu sy rb row
  obtain ⟨_,_,_,_,final,_⟩ := thermal_raw_shell w k' l' two three eu sy rb last
  obtain ⟨⟨g,pg,weight,_⟩,_⟩ := thermal_weight_iff w k' l' two three eu sy rb row last first final lt
  obtain ⟨a,pa,va,_⟩ := thermal_divide w pv pg
  exact ⟨a,pa,x,t,d,c,j,z,T,E,C,J,q,p,v,g,row,last,read,endpt,lt,qv,weight,va⟩

/-- Evaluate the candidate h*j on the measured quadrance width. -/
theorem thermal_secant_scale (w : rw_marked Q e o f M D P)
    (hv : am_mul Q e o h v q) (hj : am_mul Q e o h j R)
    (qj : am_mul Q e o q j l) (pv : ro_positive Q e o v) :
    am_mul Q e o v R l := by
  have rv := am_star_axis w (ro_self w pv.1)
  obtain ⟨a,vr,_⟩ := am_total w rv R
  exact am_move w vr am_refl am_refl (am_rev (am_assoc w (aq_comm w hv rv) hj qj vr))

#print axioms thermal_secant_exists
#print axioms thermal_secant_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
