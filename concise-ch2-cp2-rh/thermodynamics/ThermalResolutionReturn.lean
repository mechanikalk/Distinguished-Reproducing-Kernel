import ThermalResolvedWeight
import ThermalScaleUnit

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

/-- A completed refinement preserves the old endpoints exactly
    when its form diagonal is a positive count multiple of the old
    one. Every such refinement returns the same pair and interval. -/
theorem thermal_resolution_return (given : (∃ x y, Q x y) ∧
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
        am_mul Q e o r a e ∧ am_mul Q e o s b a ∧
        (∃ x p d c j T U V W A F, ShellRow Q e o K L x r p d c j ∧
          PartitionTally Q e o e T U ∧ PartitionTally Q e o s V W ∧
          ScaleAnchor Q e o s d c j T U V W A F a b ∧
          ∀ G N i z, ScaleAnchor Q e o s d c j T U V W G N i z →
            SameRow Q G A ∧ SameRow Q N F ∧ SameRow Q i a ∧ SameRow Q z b) ∧
        (∃ x h q t p E C J H G N, ap_value Q e o x x a ∧ ShellRow Q e o K L x h p E C J ∧
          IntrinsicSum Q e a h ∧ IntrinsicSum Q q t e ∧ am_mul Q e o h t e ∧
          (¬ SpanReach Q e o q e) ∧ IntrinsicSum Q s s H ∧ ro_less Q e o s H ∧
          PartitionRefinement Q e o q s ∧ PartitionRefinement Q e o q H ∧
          RefinedReading Q e o K L h s a b G N ∧ RefinedReading Q e o K L h H a b G N) ∧
        (∀ m, ro_real_square Q e o m →
          ∃ x h p d c j q t G N, ap_value Q e o x x m ∧ ShellRow Q e o K L x h p d c j ∧
            IntrinsicSum Q e m h ∧ IntrinsicSum Q q t e ∧ ro_positive Q e o t ∧
            am_mul Q e o h t e ∧ am_mul Q e o t m q ∧ StepLoss Q e o d c Y B G N ∧
            ((∃ H, PartitionRefinement Q e o q H) ↔
              ∃ k n, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ rc_count Q e o n ∧ am_mul Q e o k m n) ∧
            ∀ H, (PartitionRefinement Q e o q H ↔
              rc_count Q e o H ∧ ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ am_mul Q e o k h H) ∧
              (PartitionRefinement Q e o q H ↔ RefinedReading Q e o K L h H a b G N) ∧
              ∀ i z, RefinedReading Q e o K L h H a b i z → SameRow Q i G ∧ SameRow Q z N) ∧
        ∀ x h p d c j y H t E C J k i l v,
          ShellRow Q e o K L x h p d c j → ShellRow Q e o K L y H t E C J → ro_less Q e o h H →
          rc_count Q e o k → ¬ SameRow Q k o → am_mul Q e o k h i → rc_count Q e o i →
          rc_count Q e o l → ¬ SameRow Q l o → am_mul Q e o l H v → rc_count Q e o v →
          (∃ g, ro_positive Q e o g ∧ ShellWeight Q e o K L Y B h d j H g ∧
            ∀ z, ShellWeight Q e o K L Y B h d j H z ↔ SameRow Q z g) ∧
          ∀ g, ShellWeight Q e o K L Y B h d j H g ↔
            ∃ A F G N, RefinedReading Q e o K L h i a b A F ∧
              RefinedReading Q e o K L H v a b G N ∧ IntrinsicSum Q A g G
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
  obtain ⟨a,b,pa,_,_,ae,ra,sb,_⟩ := thermal_census_shifts w two three
  refine ⟨r,s,u,Y,B,a,b,two,three,eu,sy,rb,ra,sb,?_,
    thermal_resolution_half w kc lp two three eu sy rb ra sb pa ae,?_,?_⟩
  · obtain ⟨x,p,d,c,j,xx,row⟩ := thermal_curve_at w kc lp (ro_unit w).1 two
    obtain ⟨_,rr,rc,_⟩ := thermal_coefficients w kc lp row
    obtain ⟨_,sc,cd,_⟩ := thermal_scale_unit w two three rr rc
    obtain ⟨_,A,F,_,first,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
    obtain ⟨T,U,base⟩ := thermal_projection_totals w (count_one w)
    obtain ⟨V,W,full⟩ := thermal_projection_totals w (rc_succ (rc_succ (count_one w) two) three)
    have one := (thermal_tally_iff w kc lp).mpr base
    have next := (thermal_tally_iff w kc lp).mpr full
    have ref := thermal_scale_anchor_at w kc lp two three eu sy rb ra sb xx row first one next
    exact ⟨x,p,d,c,j,T,U,V,W,A,F,row,one,next,ref,
      fun _ _ _ _ test => thermal_scale_anchor_unique w sc cd test ref⟩
  · intro m nm
    obtain ⟨h,em⟩ := (an_group w).reversible.toProbeSum.total e m
    obtain ⟨x,p,d,c,j,xx,row⟩ := thermal_curve_at w kc lp nm em
    obtain ⟨q,t,qt,pt,ht,tm,_⟩ := thermal_span_sphere (U':=SameRow Q x) w kc lp am_refl xx em
    obtain ⟨_,G,N,_,last,only,_⟩ := thermal_raw_shell w kc lp two three eu sy rb row
    refine ⟨x,h,p,d,c,j,q,t,G,N,xx,row,em,qt,pt,ht,tm,last,
      thermal_refinement_exists w kc lp nm em qt pt ht tm,?_⟩
    intro H
    have test := thermal_resolution (H:=H) (G:=G) (N:=N) w kc lp two three eu sy rb ra sb nm em qt pt ht tm row
    exact ⟨thermal_refinement_iff w kc lp nm em qt pt ht tm,
      ⟨fun grid => test.mpr ⟨grid,last⟩,fun read => (test.mp read).1⟩,
      fun _ _ trial => only _ _ (thermal_refined_sound w kc lp two three eu sy rb ra sb row trial)⟩
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right lt ck nk kh ci cl nl lh cv =>
    thermal_resolved_weight w kc lp two three eu sy rb ra sb left right lt ck nk kh ci cl nl lh cv

#print axioms thermal_resolution_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
