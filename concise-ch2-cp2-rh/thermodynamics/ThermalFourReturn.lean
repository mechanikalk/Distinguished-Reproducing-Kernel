import ThermalFourGrid
import ThermalRetainedContact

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

/-- Every positive retained observation determines an attained
    partition for the four quadrances. Retaining just the two
    contact quadrances forces that whole partition. -/
theorem thermal_four_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result :=
      ∃ r s f', IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧ IntrinsicSum Q r s f' ∧
        rc_count Q e o e ∧ (¬ SameRow Q e o) ∧
        (∀ i, rc_count Q e o i → ∃ U', RetentionAfter Q e o K L (SameRow Q o) i U') ∧
        ∀ i U', ¬ SameRow Q i o → RetentionAfter Q e o K L (SameRow Q o) i U' →
          ∃ x m z p T S q t a b h H Y Z n v F G k l A N U V I L' R' g u w' i j j' y y' c d R W,
          RadiusPeak Q e o U' x m ∧ NearestContact Q e o U' z p ∧ Q x z ∧ am_mul Q e o m p e ∧
          PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
          IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q q t e ∧
          CoupledModes Q e o K L r s m p T S F G k l A N U V ∧
          RadialCell Q e o h q m ∧ RadialCell Q e o H a n ∧
          RadialCell Q e o Y t p ∧ RadialCell Q e o Z b v ∧
          IntrinsicSum Q e m h ∧ am_mul Q e o h t e ∧
          am_mul Q e o s h g ∧ ro_positive Q e o u ∧ am_mul Q e o g u e ∧
          am_mul Q e o u r b ∧ am_mul Q e o u s t ∧ IntrinsicSum Q b u t ∧
          am_mul Q e o m r i ∧ am_mul Q e o m s j ∧ am_mul Q e o u i a ∧
          am_mul Q e o u j q ∧ am_mul Q e o u m w' ∧ IntrinsicSum Q a w' q ∧
          IntrinsicSum Q e j' g ∧ ap_value Q e o y y j' ∧ IntrinsicSum Q y' u e ∧
          (∀ z', ap_value Q e o z' z' y' → MatchedRows Q e o K L (SameRow Q y) z') ∧
          UnitPartition Q e o y' (SpanGrid Q e o y') ∧ SpanReach Q e o y' e ∧
          ProjectionCensus Q e o m h c ∧ ProjectionCensus Q e o j' g R ∧
          am_mul Q e o s s d ∧ am_mul Q e o d c R ∧ am_mul Q e o g g R ∧
          am_mul Q e o s I f' ∧ IntrinsicSum Q A I L' ∧ IntrinsicSum Q A A R' ∧
          EntropyBand Q e o A N L' R' ∧ rc_count Q e o W ∧ am_mul Q e o f' h W ∧ am_mul Q e o g I W ∧
          SpanReach Q e o y' q ∧ SpanReach Q e o y' a ∧ SpanReach Q e o y' t ∧ SpanReach Q e o y' b ∧
          ∀ x' z', IntrinsicSum Q x' z' e → ro_positive Q e o z' →
            ((SpanReach Q e o x' b ∧ SpanReach Q e o x' t) ↔
              ∀ i, SpanReach Q e o y' i → SpanReach Q e o x' i) ∧
            ((SpanReach Q e o x' b ∧ SpanReach Q e o x' t) →
              SpanReach Q e o x' e ∧ SpanReach Q e o x' q ∧ SpanReach Q e o x' a)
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
  obtain ⟨f',five⟩ := (an_group w).reversible.toProbeSum.total r s
  refine ⟨r,s,f',two,three,five,count_one w,am_one_live w,
    fun _ ci => thermal_retention_exists _ _ _ ci,?_⟩
  intro i' U' ni run
  obtain ⟨_,x,m,z,p,cm,nm,_,_,peak,_,_,_,_,_,_,mp,_,hit,_,near,_⟩ :=
    thermal_retained_contact w ee kc lp ni run
  obtain ⟨T,S,q,t,F,G,k,l,A,N,U,V,I,L',R',top,cold,_,_,tt,ss,qt,pair,sf,_,al,aa,band⟩ :=
    thermal_coupled_at w kc lp two three five cm nm mp
  obtain ⟨h,H,Y,Z,a,b,i₁,j₁,n,v,one,next,third,last,em,ht,rq,sa,rt,sb⟩ :=
    thermal_four_cells w two tt ss qt pair
  obtain ⟨g,u,w',i,j,sh,pu,gu,ur,us,bu,mr,ms,ui,uj,um,aw⟩ :=
    thermal_four_ranks w two three cm em qt ht rq sa rt sb
  obtain ⟨j',y,y',c,d,R,W,ej,yy,yu,sphere,cov,endpt,grid,allGrid,square,dc,gg,cw,kh,gf⟩ :=
    thermal_four_grid w kc lp two three five cm em sh pu gu sf
  exact ⟨x,m,z,p,T,S,q,t,a,b,h,H,Y,Z,n,v,F,G,k,l,A,N,U,V,I,L',R',g,u,w',i,j,j',y,y',c,d,R,W,
    peak,near,hit,mp,top,cold,tt,ss,qt,pair,one,next,third,last,em,ht,sh,pu,gu,ur,us,bu,
    mr,ms,ui,uj,um,aw,ej,yy,yu,sphere,cov,endpt,grid,allGrid,square,dc,gg,sf,al,aa,band,cw,kh,gf,
    thermal_four_test w two three cm qt pu yu ur us bu mr ms ui uj um aw endpt⟩

#print axioms thermal_four_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
