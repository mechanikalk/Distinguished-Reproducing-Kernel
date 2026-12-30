import ThermalCompactAgain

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

/-- Every emitted cell is reproduced two evaluations from the
    target collection if it covers the source radii and both return. -/
theorem thermal_pass_compare (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {U' V' : X → Prop} (back : PairPass Q e o K L U' U') (loop : PairPass Q e o K L V' V')
    (cof : ∀ x r, U' x → ap_value Q e o x x r → InsideRadii Q e o V' r) :
    ∀ z, PairedOutputs Q e o K L U' z →
      PairedOutputs Q e o K L (PairedOutputs Q e o K L V') z := by
  rintro z (⟨x,y,ux,uy,kz⟩|hit)
  · exact thermal_compact_again w ee kc lp two back loop cof ux uy kz
  have step : PairPass Q e o K L V' (PairedOutputs Q e o K L V') :=
    thermal_pass_step (fun _ => Iff.rfl)
  have carry := thermal_partner_transport w ee kc lp (U':=U') (V':=V') cof z hit
  exact .inr (thermal_partner_transport w ee kc lp (thermal_pass_radii w kc step) z carry)

/-- The bare replacement rule has no nonconstant finite cycle.
    Inclusion of inputs is a conclusion on a return. -/
theorem thermal_pass_period (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (U' : X → Prop) :
    PairPass Q e o K L U' U' ↔ ∀ z, PairedOutputs Q e o K L U' z ↔ U' z := by
  refine ⟨?_,thermal_pass_step⟩
  intro loop
  let F := PairedOutputs Q e o K L
  have more := thermal_pass_compare w ee kc lp two loop loop (thermal_pass_radii w kc loop)
  have keep : ∀ z, U' z → F U' z := by
    refine loop (fun B' => ∀ z, B' z → F B' z) ?_ ?_
    · intro B' same z bz
      exact thermal_pair_map Q e o K L (fun y => (same y).mp) z (more z ((same z).mpr bz))
    intro A' B' prior same z bz
    exact thermal_pair_map Q e o K L (fun y ay => (same y).mp (prior y ay)) z ((same z).mpr bz)
  have stay : ∀ z, F U' z → U' z := by
    refine loop (fun B' => ∀ z, F U' z → B' z) (fun _ same z => (same z).mp) ?_
    intro A' B' prior same z hit
    exact (same z).mp (thermal_pair_map Q e o K L (fun y uy => prior y (keep y uy)) z hit)
  exact fun z => ⟨stay z,keep z⟩

/-- A returning collection is completely determined by how
    far its attained squared radii extend. -/
theorem thermal_pass_order (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r)
    {U' V' : X → Prop} (back : PairPass Q e o K L U' U') (loop : PairPass Q e o K L V' V') :
    (∀ z, U' z → V' z) ↔ ∀ x m, U' x → ap_value Q e o x x m → InsideRadii Q e o V' m := by
  refine ⟨fun incl x m ux xx => thermal_pass_radii w kc loop x m (incl x ux) xx,?_⟩
  intro cof z uz
  have left := (thermal_pass_period w ee kc lp two U').mp back
  have right := (thermal_pass_period w ee kc lp two V').mp loop
  have emit := thermal_pass_compare w ee kc lp two back loop cof z ((left z).mpr uz)
  exact (right z).mp (thermal_pair_map Q e o K L (fun y => (right y).mp) z emit)

#print axioms thermal_pass_compare
#print axioms thermal_pass_period
#print axioms thermal_pass_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
