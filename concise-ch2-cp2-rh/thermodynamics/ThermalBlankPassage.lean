import ThermalSpreadMean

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

/-- At two consecutive peaks a direct passage from no blank to a
    split, a strict intermediate quadrance and a positive mixture of
    the two spreads are equivalent. Both endpoint values are attained. -/
theorem thermal_blank_passage (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (ee : Q e e)
    (two : IntrinsicSum Q e e r) {V' : X → Prop}
    (nz : ¬ SameRow Q n o) (run : RetentionAfter Q e o K L (SameRow Q o) n V')
    (top : RadiusPeak Q e o V' y m)
    (later : RadiusPeak Q e o (RetainedRows Q e o K L V') z j)
    (mix : MixedReadings Q e o y z h k t s) :
    let Y' := RetainedRows Q e o K L V'
    (∀ q, SingleBlank Q e o L V' q ↔ SameRow Q q t) ∧
    (∀ q, SingleBlank Q e o L Y' q ↔ SameRow Q q s) ∧
    ∀ q, (SpreadMean Q e o t s q ↔ ro_less Q e o s q ∧ ro_less Q e o q t) ∧
      (SpreadMean Q e o t s q ↔ (¬ ∃ x, BlankOn Q e o L V' q x) ∧ SplitBlank Q e o L Y' q) ∧
      (SpreadMean Q e o t s q → (∃ H b, RadialCell Q e o H q b) ∧
        ∀ i W', RetentionAfter Q e o K L (SameRow Q o) i W' → ¬ SingleBlank Q e o L W' q) ∧
      ∀ u v, IntrinsicSum Q u v e → CutMoment Q e o t s u v q →
        ∀ a b, IntrinsicSum Q a b e → (CutMoment Q e o t s a b q ↔ SameRow Q a u ∧ SameRow Q b v) := by
  intro Y'
  have keep := mix
  obtain ⟨hy,kz,_,_,ht,ks,_,st,_⟩ := keep
  obtain ⟨_,one,old⟩ := thermal_peak_window w k' l' ee two nz run top hy ht
  obtain ⟨a,na⟩ := (an_group w).reversible.toProbeSum.total n e
  have pa := ro_rise w (roc_nonnegative w (thermal_retention_count run)) (ro_unit w) na
  obtain ⟨_,single,new⟩ := thermal_peak_window w k' l' ee two pa.2
    (thermal_retention_step run na) later kz ks
  refine ⟨one,single,?_⟩
  intro q
  obtain ⟨between,unique⟩ := thermal_spread_mean (q:=q) w
    (inverse_positive w (compact_positive w kz) ks).1 st
  have skip := fun {u v} pu pv uv (avg : CutMoment Q e o t s u v q) =>
    thermal_spread_skipped w k' l' ee two nz run top later mix pu pv uv avg
  refine ⟨between,⟨?_,?_⟩,?_,unique⟩
  · rintro ⟨_,_,pu,pv,uv,avg⟩
    obtain ⟨_,_,_,none,many,_⟩ := skip pu pv uv avg
    exact ⟨none,many⟩
  · rintro ⟨none,many⟩
    have hit := many
    obtain ⟨x,_,⟨⟨u,read⟩,_⟩,_⟩ := hit
    obtain ⟨b,xx,_⟩ := ap_total w x x
    obtain ⟨H,eb⟩ := (an_group w).reversible.toProbeSum.total e b
    have cell : RadialCell Q e o H q b :=
      ⟨x,u,(shell_equations (m:=o) w xx).1.mpr eb,xx,read⟩
    exact between.mpr ⟨(new H q b cell).2.mp many,(old H q b cell).1.mp none⟩
  rintro ⟨_,_,pu,pv,uv,avg⟩
  obtain ⟨_,_,cell,_,_,out⟩ := skip pu pv uv avg
  exact ⟨cell,out⟩

#print axioms thermal_blank_passage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
