import ThermalRetentionAdjacent
import ThermalPeakWindow
import ThermalMixedReadings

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

/-- With positive unit fractions the reported spread lies strictly
    between the two measured spreads. -/
theorem thermal_spread_between (w : rw_marked Q e o f M D P)
    (rs : Aligned Q e s) (st : ro_less Q e o s t)
    (pu : ro_positive Q e o u) (pv : ro_positive Q e o v) (uv : IntrinsicSum Q u v e)
    (avg : CutMoment Q e o t s u v q) :
    ro_less Q e o s q ∧ ro_less Q e o q t := by
  obtain ⟨d,pd,sd⟩ := st
  obtain ⟨i,du,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) u
  obtain ⟨j,dv,_⟩ := am_total w (ad_axis w du) v
  obtain ⟨_,_,tu,sv,add⟩ := avg
  have si := (thermal_moment_reduce w (an_swap w uv) sd (am_one_right w rs) du).mp
    ⟨_,_,sv,tu,an_swap w add⟩
  have ij := ag_distrib w uv du dv (am_one_right w (ad_axis w du))
  have qj := an_swap w (az_rotate w (an_swap w ij) (an_swap w si) (an_swap w sd))
  exact ⟨⟨i,ro_times w pd pu du,si⟩,j,ro_times w pd pv dv,qj⟩

/-- A proper mixture of consecutive peak spreads is a realizable
    quadrance. It passes from no blank to a split and is never the
    single-blank reading of any stage from the same start. -/
theorem thermal_spread_skipped (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (ee : Q e e)
    (two : IntrinsicSum Q e e r) {V' : X → Prop}
    (nz : ¬ SameRow Q n o) (run : RetentionAfter Q e o K L (SameRow Q o) n V')
    (top : RadiusPeak Q e o V' y m)
    (later : RadiusPeak Q e o (RetainedRows Q e o K L V') z j)
    (mix : MixedReadings Q e o y z h k t s)
    (pu : ro_positive Q e o u) (pv : ro_positive Q e o v) (uv : IntrinsicSum Q u v e)
    (avg : CutMoment Q e o t s u v q) :
    ro_less Q e o s q ∧ ro_less Q e o q t ∧ (∃ H b, RadialCell Q e o H q b) ∧
    (¬ ∃ x, BlankOn Q e o L V' q x) ∧
    SplitBlank Q e o L (RetainedRows Q e o K L V') q ∧
    ∀ i W', RetentionAfter Q e o K L (SameRow Q o) i W' → ¬ SingleBlank Q e o L W' q := by
  obtain ⟨hy,kz,_,_,ht,ks,_,st,_⟩ := mix
  obtain ⟨te,_,old⟩ := thermal_peak_window w k' l' ee two nz run top hy ht
  obtain ⟨a,na⟩ := (an_group w).reversible.toProbeSum.total n e
  have pa := ro_rise w (roc_nonnegative w (thermal_retention_count run)) (ro_unit w) na
  obtain ⟨_,_,new⟩ := thermal_peak_window w k' l' ee two pa.2
    (thermal_retention_step run na) later kz ks
  obtain ⟨sq,qt⟩ := thermal_spread_between w (ad_axis w (am_reverse w ks)) st pu pv uv avg
  have ps := inverse_positive w (compact_positive w kz) ks
  have pq := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp ps) sq)
  obtain ⟨a',pa',qa⟩ := ro_trans w qt te
  obtain ⟨H,b,cell⟩ := thermal_blank_shell w pq.1 pa' qa
  have none := (old H q b cell).1.mpr qt
  have many := (new H q b cell).2.mpr sq
  exact ⟨sq,qt,⟨H,b,cell⟩,none,many,fun _ _ other => thermal_skipped_blank run none many other⟩

#print axioms thermal_spread_between
#print axioms thermal_spread_skipped
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
