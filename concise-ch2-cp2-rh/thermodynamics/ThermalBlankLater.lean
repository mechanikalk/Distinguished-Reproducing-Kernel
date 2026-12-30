import ThermalBlankStage
import ThermalRatioExchange
import ThermalRetentionAdd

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

/-- For every positive continuation the earlier unique blank splits.
    The later unique blank is at a quadrance with no earlier blank. -/
theorem thermal_blank_later (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) {V' W' : X → Prop}
    (nz : ¬ SameRow Q n o) (run : RetentionAfter Q e o K L (SameRow Q o) n V')
    (top : RadiusPeak Q e o V' d m) (mp : am_mul Q e o m p e)
    (first : RadialCell Q e o x t p)
    (none : ∀ h q a, RadialCell Q e o h q a → ro_less Q e o q t →
      ¬ ∃ z, BlankOn Q e o L V' q z)
    (nj : ¬ SameRow Q j o) (next : RetentionAfter Q e o K L V' j W') :
    SplitBlank Q e o L W' t ∧
    ∃ b, SingleBlank Q e o L W' b ∧ ro_less Q e o b t ∧ ¬ ∃ z, BlankOn Q e o L V' b z := by
  obtain ⟨cm,nm,_⟩ := thermal_retained_count w k' l' nz run top
  obtain ⟨c,nj'⟩ := (an_group w).reversible.toProbeSum.total n j
  have nc := (ro_rise w (roc_nonnegative w (thermal_retention_count run))
    ⟨roc_nonnegative w (thermal_retention_count next),nj⟩ nj').2
  have after := thermal_retention_add w run next c nj'
  obtain ⟨_,l,_,_,_,b,_,_,high,lv,_,last,_,one,counts⟩ :=
    thermal_blank_stage w ee k' l' two nc after
  obtain ⟨_,y,a,_,later,_,_,_,growth⟩ := thermal_retention_growth w k' l' top next
  have ml := thermal_strict_weak w (growth nj).1 (high.2.2 y a later.1 later.2.1)
  have bt := (thermal_cell_order w last first).1.mp
    (thermal_contact_order w ⟨roc_nonnegative w cm,nm⟩ ml mp lv)
  exact ⟨(counts _ _ _ first).2.mpr bt,b,(one b).mpr am_refl,bt,none _ _ _ last bt⟩

#print axioms thermal_blank_later
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
