import ThermalCensusGap
import ThermalCensusEndpoint
import ThermalCensusUnit
import ThermalCensusEntropy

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

/-- Compare the two ranges of observations with both unweighted
    measurements, for every unit and every nonnegative squared radius.
    The two readings pick the same interval endpoint. -/
theorem thermal_census_weight (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s u Y B a b, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      IntrinsicSum Q e u o ∧ am_mul Q e o s Y u ∧ am_mul Q e o r B u ∧
      ro_positive Q e o a ∧ ro_positive Q e o b ∧ ro_less Q e o b a ∧ ro_less Q e o a e ∧
      am_mul Q e o r a e ∧ am_mul Q e o s b a ∧
      (∀ z, am_mul Q e o r z e ↔ SameRow Q z a) ∧
      (∀ z, am_mul Q e o s z a ↔ SameRow Q z b) ∧
      rc_count Q e o e ∧ ro_positive Q e o e ∧
      (∀ m p, rc_count Q e o m → ¬ SameRow Q m o → am_mul Q e o m p e →
        ∃ T S f g y z A N U V h l j d, CoupledModes Q e o K L r s m p T S f g y z A N U V ∧
          IntrinsicSum Q A h l ∧ IntrinsicSum Q A A j ∧ EntropyBand Q e o A N l j ∧
          IntrinsicSum Q b b d ∧ IntrinsicSum Q d h r ∧
          ∀ W c i k, IntrinsicSum Q W W i → IntrinsicSum Q c c k →
            (IntrinsicSum Q W b c ↔ ∃ t, IntrinsicSum Q i r t ∧ IntrinsicSum Q k h t)) ∧
      (∀ m, ro_real_square Q e o m →
        ∃ x h p d c j A F, ap_value Q e o x x m ∧ ShellRow Q e o K L x h p d c j ∧
          StepLoss Q e o d c Y B A F) ∧
      ∀ m x h p d c j A F, ap_value Q e o x x m → ShellRow Q e o K L x h p d c j →
        StepLoss Q e o d c Y B A F → IntrinsicSum Q e m h ∧ am_mul Q e o h h c ∧
        (rc_count Q e o m → ProjectionCensus Q e o m h c ∧
          ∃ T U z, ProjectionTotals Q e o m T U ∧ rc_count Q e o T ∧ rc_count Q e o U ∧
            am_mul Q e o s U z ∧ IntrinsicSum Q T z j ∧
            (∀ t v, ProjectionTotals Q e o m t v ↔ SameRow Q t T ∧ SameRow Q v U) ∧
            ∀ t v, ProjectionTotals Q e o m t v ↔
              ∃ i l, am_mul Q e o m a i ∧ am_mul Q e o m b l ∧ IntrinsicSum Q t i F ∧ IntrinsicSum Q A l v) ∧
        ∃ y H q E C J G N, ap_value Q e o y y h ∧ ShellRow Q e o K L y H q E C J ∧
          StepLoss Q e o E C Y B G N ∧ IntrinsicSum Q h e H ∧
          (∃ z, IntrinsicSum Q h a z ∧ IntrinsicSum Q F z N ∧ (rc_count Q e o m → ¬ rc_count Q e o z)) ∧
          (∃ W, ro_positive Q e o W ∧ ShellWeight Q e o K L Y B h d j H W ∧
            IntrinsicSum Q A W G ∧ IntrinsicSum Q W b c ∧ (rc_count Q e o m → ¬ rc_count Q e o W)) ∧
          (∀ W, ShellWeight Q e o K L Y B h d j H W ↔ IntrinsicSum Q W b c) ∧
          ∃ v t, am_mul Q e o s c v ∧ IntrinsicSum Q h v t ∧ IntrinsicSum Q j t J ∧
            (∀ X' Y' U' Z', ro_real_square Q e o X' → am_mul Q e o X' X' Y' →
              am_mul Q e o s Y' U' → IntrinsicSum Q X' U' Z' → IntrinsicSum Q j Z' J →
              SameRow Q X' h ∧ SameRow Q Y' c) ∧
            ∀ z n k P' D' C' J', ap_value Q e o z z n → ShellRow Q e o K L z k P' D' C' J' →
              (IntrinsicSum Q j t J' ↔ SameRow Q n h) ∧
              ((∃ g, ShellWeight Q e o K L Y B h d j k g ∧ IntrinsicSum Q g b c) ↔ SameRow Q n h)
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
  obtain ⟨a,b,pa,pb,ba,ae,ra,sb,first,last⟩ := thermal_census_shifts w two three
  refine ⟨r,s,u,Y,B,a,b,two,three,eu,sy,rb,pa,pb,ba,ae,ra,sb,first,last,count_one w,ro_unit w,?_,?_,?_⟩
  · intro m p cm nm mp
    obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
    obtain ⟨T,S,_,_,f,g,y,z,A,N,U,V,h,l,j,_,_,_,_,_,_,_,pair,sh,_,al,aj,band⟩ :=
      thermal_coupled_at w kc lp two three five cm nm mp
    obtain ⟨d,bb,dh⟩ := thermal_entropy_displacement w two three five ra sb sh
    exact ⟨T,S,f,g,y,z,A,N,U,V,h,l,j,d,pair,al,aj,band,bb,dh,
      fun _ _ _ _ ww cc => thermal_entropy_corrects w bb dh ww cc⟩
  · intro m nm
    obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
    obtain ⟨x,p,d,c,j,xx,row⟩ := thermal_curve_at w kc lp nm em
    obtain ⟨_,A,F,_,loss,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
    exact ⟨x,h,p,d,c,j,A,F,xx,row,loss⟩
  intro m x h p d c j A F xx row loss
  have em := (shell_equations (m:=o) w xx).1.mp row.1
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w kc lp row
  have ph := compact_positive w row.1
  obtain ⟨H,he⟩ := (an_group w).reversible.toProbeSum.total h e
  obtain ⟨y,q,E,C,J,yy,next⟩ := thermal_curve_at w kc lp ph.1 (an_swap w he)
  obtain ⟨_,G,N,_,other,_⟩ := thermal_raw_shell w kc lp two three eu sy rb next
  obtain ⟨⟨z,ha,fz⟩,⟨W,pw,measure,aw⟩,test,v,t,sc,hv,jt,only⟩ :=
    thermal_shell_step_counts w kc lp two three eu sy rb ra sb row next loss other he
  have wb := (test W).mp measure
  refine ⟨em,hh,?_,y,H,q,E,C,J,G,N,yy,next,other,he,⟨z,ha,fz,?_⟩,⟨W,pw,measure,aw,wb,?_⟩,
    test,v,t,sc,hv,jt,only,?_⟩
  · intro cm
    exact ⟨(thermal_census_shape w cm em hh).mpr ⟨am_refl,am_refl⟩,
      thermal_census_endpoint w kc lp two three eu sy rb ra sb cm xx row loss⟩
  · exact fun cm cz => thermal_census_gap w pa ae ha (rc_succ cm (an_swap w em)) cz
  · intro cm cw
    have ch := rc_succ cm (an_swap w em)
    exact thermal_census_gap w pb (ro_trans w ba ae) wb cw (count_mul w ch ch hh)
  intro z n k P' D' C' J' zz out
  exact ⟨thermal_curve_unit w kc lp hh hc cj ph two three sc hv zz out,
    thermal_census_unit w kc lp two three eu sy rb ra sb row loss zz out⟩

#print axioms thermal_census_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
