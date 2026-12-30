import ThermalCensusCooling
import ThermalCurveOrder
import ThermalCensusCollision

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

/-- Count all recovered count readings of the two slots of a
    measured shell. Recover the same number independently from the
    nearest contact and from the diagonal of the next collection. -/
theorem thermal_census_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s k ∧
      rc_count Q e o e ∧ (¬ SameRow Q e o) ∧
      (∃ c, am_mul Q e o r r c ∧ ProjectionCensus Q e o e r c) ∧
      (∀ m a, ShellProjection Q e o m a ↔ ro_real_square Q e o a ∧ RadialLe Q e o a m) ∧
      (∀ m, rc_count Q e o m →
        ∃ x h t d c j, ap_value Q e o x x m ∧ ShellRow Q e o K L x h t d c j ∧
          IntrinsicSum Q e m h ∧ am_mul Q e o h h c ∧ am_mul Q e o h c d ∧
          ProjectionCensus Q e o m h c ∧
          (∀ A B, ProjectionCensus Q e o m A B ↔ SameRow Q A h ∧ SameRow Q B c) ∧
          (∀ a b, ShellReports Q e o m a b ↔ ∃ u v, BandCell Q e o m a b u v) ∧
          (∀ a b, ShellReports Q e o m a b → ∃ i, ProjectionIndex Q e o h a b i) ∧
          (∀ a b x y i j, ShellReports Q e o m a b → ShellReports Q e o m x y →
            ProjectionIndex Q e o h a b i → ProjectionIndex Q e o h x y j →
              (SameRow Q i j ↔ SameRow Q a x ∧ SameRow Q b y)) ∧
          (∀ i, (∃ a b, ShellReports Q e o m a b ∧ ProjectionIndex Q e o h a b i) ↔
            rc_count Q e o i ∧ ro_less Q e o i c)) ∧
      (∀ i, rc_count Q e o i → ¬ SameRow Q i o →
        ∃ U', RetentionAfter Q e o K L (SameRow Q o) i U') ∧
      ∀ i U', ¬ SameRow Q i o → RetentionAfter Q e o K L (SameRow Q o) i U' →
        ∃ x m y p, RadiusPeak Q e o U' x m ∧ NearestContact Q e o U' y p ∧
          rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ am_mul Q e o m p e ∧ Q x y ∧ L x y o ∧
          ∃ d n h c T S v t l, K x x d ∧
            RadiusPeak Q e o (RetainedRows Q e o K L U') d n ∧ ro_less Q e o m n ∧
            ProjectionCensus Q e o m h c ∧ IntrinsicSum Q e m h ∧ am_mul Q e o h h c ∧
            PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
            ro_positive Q e o S ∧ IntrinsicSum Q T T v ∧ IntrinsicSum Q S S t ∧
            IntrinsicSum Q v t e ∧ am_mul Q e o h t e ∧ am_mul Q e o t t l ∧
            am_mul Q e o c l e ∧ hs_cube Q e o c n ∧
            (∀ z, am_mul Q e o z l e ↔ SameRow Q z c) ∧
            (∀ z, am_star Q e o z z → (hs_cube Q e o z n ↔ SameRow Q z c)) ∧
          (∀ y u a, U' y → ap_value Q e o y y m → ap_value Q e o y e u →
            ap_value Q e o u u a → SameRow Q a m) ∧
          (∀ a b, ShellReports Q e o m a b ↔ rc_count Q e o a ∧ rc_count Q e o b ∧
            ∃ y z g, PartnerProjection Q e o K L U' v t y a ∧ PartnerProjection Q e o K L U' v t z b ∧
              L y z g ∧ RetainedRows Q e o K L U' g) ∧
          ∀ a b, ShellReports Q e o m a b →
            ((∃ y z, PartnerProjection Q e o K L U' v t y a ∧
              PartnerProjection Q e o K L U' v t z b ∧ L y z d) ↔ SameRow Q a b)
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lp⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  obtain ⟨c,rr,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) r
  refine ⟨r,s,k,two,three,five,count_one w,am_one_live w,
    ⟨c,rr,(thermal_census_shape w (count_one w) two rr).mpr ⟨am_refl,am_refl⟩⟩,fun _ _ => thermal_projection_iff w,?_,
    fun _ ci _ => thermal_retention_exists _ _ _ ci,?_⟩
  · intro m cm
    obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
    obtain ⟨x,t,d,c,j,xx,row⟩ := thermal_curve_at w kc lp (roc_nonnegative w cm) em
    obtain ⟨_,hh,hc,_⟩ := thermal_coefficients w kc lp row
    exact ⟨x,h,t,d,c,j,xx,row,em,hh,hc,(thermal_census_shape w cm em hh).mpr ⟨am_refl,am_refl⟩,
      fun _ _ => thermal_census_shape w cm em hh,thermal_projection_grid w cm em hh⟩
  intro i U' ni run
  obtain ⟨_,x,m,y,p,cm,nm,_,_,peak,_,_,_,_,_,_,mp,_,hit,zero,near,_⟩ :=
    thermal_retained_contact w ee kc lp ni run
  obtain ⟨d,n,h,c,T,S,v,t,l,kd,next,mn,count,em,hh,top,cold,ps,tt,ss,vt,ht,tl,cl,cube,
    inverse,root,same⟩ := thermal_census_peak w kc lp two three five cm nm mp peak
  obtain ⟨compact,cells⟩ := thermal_census_cells w kc lp sol run peak em vt ht
  exact ⟨x,m,y,p,peak,near,cm,nm,mp,hit,zero,d,n,h,c,T,S,v,t,l,kd,next,mn,count,em,hh,
    top,cold,ps,tt,ss,vt,ht,tl,cl,cube,inverse,root,compact,cells,
    thermal_census_collision w kc lp peak kd em vt ht same cells⟩

#print axioms thermal_census_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
