import ThermalReportGap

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

/-- A finite upper reading whose input is itself a diagonal
    output of the same table. There is no prescribed orbit. -/
def EmittedLoss (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b : X) (T : X → X → X → X → Prop) (A : X) : Prop :=
  ∃ z x y q R S V I F, K z z x ∧ WeightedStep Q e o K L a b x y q R S V ∧
    T R S I F ∧ IntrinsicSum Q A F I

/-- Arbitrary scalar precision identifies the entire set of upper
    bounds. No reality or order hypothesis on a proposed upper bound. -/
theorem thermal_least_upper (w : rw_marked Q e o f M D P)
    {D' : X → Prop}
    (strict : ∀ A, D' A → ro_less Q e o A Z)
    (close : ∀ h, ro_positive Q e o h → ∃ A d, D' A ∧ IntrinsicSum Q A d Z ∧
      ro_positive Q e o d ∧ ro_less Q e o d h) (c : X) :
    (∀ A, D' A → RadialLe Q e o A c) ↔ RadialLe Q e o Z c := by
  refine ⟨?_,fun zc A a => thermal_le_trans w (thermal_weak (strict A a)) zc⟩
  intro upper
  obtain ⟨A,d,hit,ad,pd,_⟩ := close e (ro_unit w)
  obtain ⟨s,ps,as'⟩ := upper A hit
  rcases ro_total w (ro_self w pd.1) (ro_self w ps) with eq|ds|sd
  · exact thermal_le_same w ((an_group w).single ((ag_rows w am_refl eq am_refl).mp ad) as')
  · exact thermal_weak ((thermal_translate w ad as').mp ds)
  obtain ⟨h,ph,ch⟩ := (thermal_translate w as' ad).mp sd
  obtain ⟨B,j,hit',bj,_,jh⟩ := close h ph
  obtain ⟨k,cj⟩ := (an_group w).reversible.toProbeSum.total c j
  have zk := thermal_le_add w (upper B hit') (thermal_le_same w am_refl) bj cj
  have zz := thermal_le_lt w zk ((thermal_translate w cj ch).mp jh)
  exact False.elim (ro_strict w zz am_refl)

#print axioms EmittedLoss
#print axioms thermal_least_upper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
