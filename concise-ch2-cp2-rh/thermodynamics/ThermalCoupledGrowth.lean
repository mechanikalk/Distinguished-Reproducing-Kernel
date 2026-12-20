import ThermalBandJump
import ThermalCoupledEntropy
import ThermalCoupledRatios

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

/-- Across a positive continuation the earlier direct upper
    endpoint already lies below the later displacement. The same
    observation supplies both energy changes and the two orders. -/
theorem thermal_coupled_growth (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {T' S' t' u' F' G' a' b' A' N' U' V' : X}
    (cm : rc_count Q e o m) (cn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (mn : ro_less Q e o m n)
    (mp : am_mul Q e o m p e) (nv : am_mul Q e o n v e)
    (tt : IntrinsicSum Q T T t) (ss : IntrinsicSum Q S S u) (tu : IntrinsicSum Q t u e)
    (tt' : IntrinsicSum Q T' T' t') (ss' : IntrinsicSum Q S' S' u') (tu' : IntrinsicSum Q t' u' e)
    (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V)
    (later : CoupledModes Q e o K L r s n v T' S' F' G' a' b' A' N' U' V')
    {E' H' : X → Prop}
    (top : RadiusPeak Q e o E' x m) (high : RadiusPeak Q e o H' y n)
    (run : RetentionAfter Q e o K L E' g H') (ng : ¬ SameRow Q g o)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S)
    (pt' : ro_positive Q e o T') (ps' : ro_positive Q e o S')
    (aa : IntrinsicSum Q A A j) (al : IntrinsicSum Q A' h l)
    (ph : ro_positive Q e o h) :
    (∃ z, K x x z ∧ H' z ∧ ro_less Q e o j z ∧ ro_less Q e o z n) ∧
    ro_less Q e o j A' ∧ ro_less Q e o j l ∧
    (∀ c d i f, EntropyBand Q e o A N c d → EntropyBand Q e o A' N' i f → ro_less Q e o c f) ∧
    ro_less Q e o F F' ∧ ro_less Q e o G G' ∧ ro_less Q e o a a' ∧ ro_less Q e o b b' ∧
    ro_less Q e o A A' ∧ ro_less Q e o N N' ∧
    (∃ h, ro_positive Q e o h ∧ IntrinsicSum Q T h T' ∧ IntrinsicSum Q S' h S) ∧
    IntrinsicSum Q e U V ∧ IntrinsicSum Q e U' V' ∧
    ∃ h, ro_positive Q e o h ∧ IntrinsicSum Q U h U' ∧ IntrinsicSum Q V h V' := by
  obtain ⟨z,xz,inside,jz,zn⟩ := thermal_band_jump w k' l' two three top high run ng cm nm mp pt ps pair aa
  obtain ⟨na,ab,pb,_⟩ := thermal_coupled_size w two three pt' ps' later
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have pn := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pm) mn)
  have ja := ro_trans w (ro_trans w jz zn) (ro_trans w
    (show ro_less Q e o n a' from ⟨v,inverse_positive w pn nv,na⟩) ⟨b',pb,ab⟩)
  obtain ⟨ff,gg,aa',bb',rise,nn⟩ := thermal_coupled_order w two three four nine cm cn nm mn mp nv tt ss tu tt' ss' tu' pair later
  exact ⟨⟨z,xz,inside,jz,zn⟩,ja,ro_trans w ja ⟨h,ph,al⟩,
    thermal_coupled_entropy w two three four nine cm cn nm mn mp nv tt ss tu tt' ss' tu' pair later,
    ff,gg,aa',bb',rise,nn,thermal_coupled_ratios w two mn tt ss tu tt' ss' tu' pair later,
    thermal_coupled_change w two three four nine cm cn nm mn mp nv tt ss tu tt' ss' tu' pair later⟩

#print axioms thermal_coupled_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
