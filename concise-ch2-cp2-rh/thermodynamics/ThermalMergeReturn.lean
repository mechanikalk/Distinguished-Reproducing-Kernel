import ThermalMergedCounts
import ThermalRetentionAdd
import ThermalPeakSpread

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

/-- Consecutive retained measurements never keep one another's
    interior cuts. Their product is the least measured refinement
    that keeps both. Both endpoints can be read on that product. -/
theorem thermal_merge_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s u Y B a b', IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
        IntrinsicSum Q e u o ∧ am_mul Q e o s Y u ∧ am_mul Q e o r B u ∧
        am_mul Q e o r a e ∧ am_mul Q e o s b' a ∧
        rc_count Q e o e ∧ (¬ SameRow Q e o) ∧
        (∀ k, rc_count Q e o k → ¬ SameRow Q k o →
          ∃ U' x m, RetentionAfter Q e o K L (SameRow Q o) k U' ∧ RadiusPeak Q e o U' x m) ∧
        ∀ k U' x m, ¬ SameRow Q k o → RetentionAfter Q e o K L (SameRow Q o) k U' →
          RadiusPeak Q e o U' x m →
          ∃ d n h H c C q t v z g R l y i b x₁ p d₁ j x₂ p₂ E J,
          K x x d ∧ RadiusPeak Q e o (RetainedRows Q e o K L U') d n ∧ ro_less Q e o m n ∧
          IntrinsicSum Q e m h ∧ IntrinsicSum Q e n H ∧
          am_mul Q e o h h c ∧ am_mul Q e o h c d ∧ am_mul Q e o d d n ∧
          am_mul Q e o H H C ∧ am_mul Q e o h H g ∧ am_mul Q e o c C R ∧
          am_mul Q e o g g R ∧ ro_less Q e o h H ∧ ro_less Q e o H g ∧
          IntrinsicSum Q q t e ∧ am_mul Q e o h t e ∧ IntrinsicSum Q v z e ∧ am_mul Q e o H z e ∧
          (∀ a, ap_value Q e o a a q → MatchedRows Q e o K L U' a) ∧
          (∀ a, ap_value Q e o a a v → MatchedRows Q e o K L (RetainedRows Q e o K L U') a) ∧
          UnitPartition Q e o q (SpanGrid Q e o q) ∧ UnitPartition Q e o v (SpanGrid Q e o v) ∧
          ProjectionCensus Q e o m h c ∧ ProjectionCensus Q e o n H C ∧
          SpanReach Q e o q t ∧ ¬ SpanReach Q e o v t ∧
          (∀ a, (SpanReach Q e o q a ∧ SpanReach Q e o v a) ↔ SameRow Q a o ∨ SameRow Q a e) ∧
          IntrinsicSum Q e l g ∧ ap_value Q e o y y l ∧ IntrinsicSum Q i b e ∧ ro_positive Q e o b ∧
          am_mul Q e o g b e ∧ (∀ a, ap_value Q e o a a i → MatchedRows Q e o K L (SameRow Q y) a) ∧
          UnitPartition Q e o i (SpanGrid Q e o i) ∧ ProjectionCensus Q e o l g R ∧
          (∀ a, SpanReach Q e o q a → SpanReach Q e o i a) ∧
          (∀ a, SpanReach Q e o v a → SpanReach Q e o i a) ∧
          (∀ a w, IntrinsicSum Q a w e → ro_positive Q e o w →
            (((∀ j, SpanReach Q e o q j → SpanReach Q e o a j) ∧
              (∀ j, SpanReach Q e o v j → SpanReach Q e o a j)) ↔
              ∀ j, SpanReach Q e o i j → SpanReach Q e o a j)) ∧
          ShellRow Q e o K L x₁ h p d₁ c j ∧ ShellRow Q e o K L x₂ H p₂ E C J ∧
          (∃ W, ro_positive Q e o W ∧ ShellWeight Q e o K L Y B h d₁ j H W ∧
            ∀ a, ShellWeight Q e o K L Y B h d₁ j H a ↔ SameRow Q a W) ∧
          ∀ W, ShellWeight Q e o K L Y B h d₁ j H W ↔
            ∃ A F G N, RefinedReading Q e o K L h g a b' A F ∧
              RefinedReading Q e o K L H g a b' G N ∧ IntrinsicSum Q A W G
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,s,_,_,_,_,_,u,Y,B,two,three,_,_,_,_,_,_,_,_,_,eu,sy,rb,_⟩ := thermal_raw_pair w kc lp
  obtain ⟨a,b',_,_,_,_,ra,sb,_⟩ := thermal_census_shifts w two three
  refine ⟨r,s,u,Y,B,a,b',two,three,eu,sy,rb,ra,sb,count_one w,am_one_live w,?_,?_⟩
  · intro k ck nk
    obtain ⟨U',x,m,run,peak,_⟩ := thermal_retention_radius w kc lp ck nk
    exact ⟨U',x,m,run,peak⟩
  intro k U' x m nk run peak
  obtain ⟨cm,nm,_⟩ := thermal_retained_count w kc lp nk run peak
  exact thermal_merged_counts w kc lp two three eu sy rb ra sb peak cm nm

#print axioms thermal_merge_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
