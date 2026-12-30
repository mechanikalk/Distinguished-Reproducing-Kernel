import ThermalPairedCells
import ThermalRatioGap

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

/-- Every nonempty finite union of rows has an attained peak. -/
theorem thermal_finite_peak (w : rw_marked Q e o f M D P) (U' : X → Prop)
    (finite : ∀ F : (X → Prop) → Prop, (∀ a, F (SameRow Q a)) →
      (∀ U a, F U → F (fun y => U y ∨ SameRow Q a y)) →
      (∀ U V, F U → (∀ y, U y ↔ V y) → F V) → F U') :
    ∃ x r, RadiusPeak Q e o U' x r := by
  obtain ⟨x,r,sx,xx,top⟩ := thermal_peak w U' finite
  refine ⟨x,r,sx,xx,?_⟩
  intro y t sy yy
  rcases ro_total w (ro_self w (ro_diag w yy)) (ro_self w (ro_diag w xx)) with eq|lt|gt
  · exact thermal_le_same w eq
  · exact thermal_weak lt
  exact False.elim (top y t sy yy gt)

/-- Reading all compact cells and all matched partner cells does not
    alter the next peak from the diagonal calculation. This remains true
    for any collection with an attained maximum, including infinite ones. -/
theorem thermal_retained_peak (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {U' : X → Prop} (peak : RadiusPeak Q e o U' x r) :
    ∃ d s h c, K x x d ∧ (∃ u, MatchedRows Q e o K L U' u ∧ L u u d) ∧
      IntrinsicSum Q e r h ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
      am_mul Q e o d d s ∧ ro_less Q e o r s ∧ RadialLe Q e o h s ∧
      RadiusPeak Q e o (RetainedRows Q e o K L U') d s ∧
      (∀ z, U' z → ¬ SameRow Q d z) ∧
      (∀ a t, RetainedRows Q e o K L U' a → ap_value Q e o a a t →
        (SameRow Q t s ↔ SameRow Q a d)) ∧
      ∀ u v a, ((U' u ∧ U' v ∧ K u v a) ∨
        (MatchedRows Q e o K L U' u ∧ MatchedRows Q e o K L U' v ∧ L u v a)) →
        SameRow Q a d → SameRow Q u v := by
  obtain ⟨d,xd,pd⟩ := (compact_entries w k').2.2 x
  obtain ⟨h,hx,c,hh,hc⟩ := (hs_compact w).mp ((k' _ _ _).mp xd)
  have er := (shell_equations (m:=o) w peak.2.1).1.mp hx
  obtain ⟨s,g,ds,rs,hg,ng,_⟩ := thermal_radius_step w peak.2.1 er hh hc
  obtain ⟨p,dp,_⟩ := am_total w (am_star_axis w (ro_self w pd.1)) d
  have dd := am_move w dp am_refl am_refl
    (ap_unique w (norm_pair_axis w ⟨d,ro_self w pd.1,dp⟩) ds)
  have cells := thermal_paired_cells w k' l' peak xd pd dd
  have newRow : ∀ z, U' z → ¬ SameRow Q d z := by
    intro z sz dz
    have sr := peak.2.2 z s sz (ap_compat w ds dz dz am_refl)
    exact ro_strict w (thermal_le_lt w sr rs) am_refl
  refine ⟨d,s,h,c,xd,thermal_matched_row w k' l' peak.1 xd,er,hh,hc,dd,rs,⟨g,ng,hg⟩,
    ⟨.inr (.inl ⟨x,x,peak.1,peak.1,xd⟩),ds,?_⟩,newRow,?_,?_⟩
  · rintro a t (sa|⟨u,v,su,sv,hit⟩|⟨u,v,su,sv,hit⟩) aa
    · exact thermal_weak (thermal_le_lt w (peak.2.2 a t sa aa) rs)
    · exact (cells u v a t (.inl ⟨su,sv,hit⟩) aa).1
    exact (cells u v a t (.inr ⟨su,sv,hit⟩) aa).1
  · rintro a t (sa|⟨u,v,su,sv,hit⟩|⟨u,v,su,sv,hit⟩) aa
    · exact ⟨fun ts => False.elim (ro_strict w
        (thermal_le_lt w (peak.2.2 a t sa aa) rs) ts),
        fun ad => False.elim (newRow a sa (am_rev ad))⟩
    · exact (cells u v a t (.inl ⟨su,sv,hit⟩) aa).2.1
    exact (cells u v a t (.inr ⟨su,sv,hit⟩) aa).2.1
  intro u v a hit ad
  obtain ⟨t,aa,_⟩ := ap_total w a a
  have checked := cells u v a t hit aa
  exact checked.2.2 (checked.2.1.mpr ad)

#print axioms thermal_finite_peak
#print axioms thermal_retained_peak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
