import ThermalNearStep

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

/-- A trial on the upper channel alone. The multiplier v is read
    back from R=vE on the same measured shell. The interval is
    closed. No condition is imposed on the lower loss. -/
def UpperTest (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b G W Y B : X) : Prop :=
  ∀ x y q R S V H T E C J v U N A F m,
    ¬ SameRow Q x o → WeightedStep Q e o K L a b x y q R S V →
    ShellRow Q e o K L y H T E C J → am_mul Q e o v E R →
    StepLoss Q e o E C G W U N → StepLoss Q e o R S Y B A F →
    am_mul Q e o v U m → RadialLe Q e o m A ∧ RadialLe Q e o A U

/-- The strict measurements imply the trial comparison in all
    representatives of the raw loss, multiplier and upper reading. -/
theorem thermal_upper_transfer (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L y h t d c j) (row' : ShellRow Q e o K L y H T E C J)
    (wd : am_mul Q e o z d R) (ve : am_mul Q e o v E R)
    (raw : StepLoss Q e o d c G W a b) (raw' : StepLoss Q e o E C G W U N)
    (loss : StepLoss Q e o R S Y B x l) (trial : StepLoss Q e o R S Y B A F)
    (za : am_mul Q e o z a s) (vu : am_mul Q e o v U m)
    (sx : ro_less Q e o s x) (xa : ro_less Q e o x a) :
    RadialLe Q e o m A ∧ RadialLe Q e o A U := by
  have eq := hs_unique w row.1 row'.1
  have au := (thermal_same_shell w k' l' row row' raw raw' eq).1
  obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w k' l' row
  obtain ⟨_,HH,HC,_⟩ := thermal_coefficients w k' l' row'
  have de := am_congr w hc HC eq (am_congr w hh HH eq eq)
  have ph := compact_positive w row'.1
  have pe := ro_times w ph (ro_times w ph ph HH) HC
  have re := am_star_axis w (ro_self w pe.1)
  have zv := (am_cancel w pe.2 (aq_comm w (am_move w wd am_refl de am_refl) re)
    (aq_comm w ve re)).mpr am_refl
  have copy := loss
  obtain ⟨_,_,_,_,sb,_⟩ := copy
  obtain ⟨_,_,_,only⟩ := thermal_step_loss w (am_closed w ve re) (ad_axis w sb) Y B
  have xA := am_trans (only _ _ loss).1 (am_rev (only _ _ trial).1)
  exact ⟨thermal_weak (ro_lt_rows w sx (am_congr w za vu zv au) xA),
    thermal_weak (ro_lt_rows w xa xA au)⟩

#print axioms UpperTest
#print axioms thermal_upper_transfer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
