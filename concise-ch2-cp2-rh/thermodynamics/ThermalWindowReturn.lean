import ThermalWindowAt
import ThermalWindowRealize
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

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The same finite reports give two distinct measured products as
    ratios of counts. Every grid retaining the two contact quadrances
    has the same ratios. The actual counts are strictly least at the
    step given by the difference of the two contact quadrances. -/
theorem thermal_window_return (given : (∃ x y, Q x y) ∧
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
        rc_count Q e o r ∧ (¬ SameRow Q r o) ∧ ro_less Q e o e r ∧
        (∀ i, rc_count Q e o i → ∃ U', RetentionAfter Q e o K L (SameRow Q o) i U') ∧
        ∀ i U', ¬ SameRow Q i o → RetentionAfter Q e o K L (SameRow Q o) i U' →
          ∃ x m z' p T S q t a b h F G k l A N U V L' R' g u d y j' R,
          RadiusPeak Q e o U' x m ∧ NearestContact Q e o U' z' p ∧ Q x z' ∧ am_mul Q e o m p e ∧
          PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
          IntrinsicSum Q T T q ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q q t e ∧
          CoupledModes Q e o K L r s m p T S F G k l A N U V ∧ EntropyBand Q e o A N L' R' ∧
          IntrinsicSum Q e m h ∧ am_mul Q e o s h g ∧
          IntrinsicSum Q a d q ∧ IntrinsicSum Q b u t ∧ am_mul Q e o u m d ∧
          IntrinsicSum Q y u e ∧ ro_positive Q e o u ∧ am_mul Q e o g u e ∧
          UnitPartition Q e o y (SpanGrid Q e o y) ∧ IntrinsicSum Q e j' g ∧
          ProjectionCensus Q e o j' g R ∧
          SpanReach Q e o y b ∧ SpanReach Q e o y t ∧
          (∀ i, rc_count Q e o i → ¬ SameRow Q i o →
            ∃ v z, IntrinsicSum Q v z e ∧ ro_positive Q e o z ∧ am_mul Q e o z i u ∧
              UnitPartition Q e o v (SpanGrid Q e o v) ∧
              SpanReach Q e o v b ∧ SpanReach Q e o v t ∧
              (ro_less Q e o e i → ro_less Q e o z u ∧ ¬ SameRow Q z u)) ∧
          ∃ n A₁ B₁ A₂ B₂ Z C₁ C₂ G₁ G₂ D W J,
          am_mul Q e o n T m ∧ am_mul Q e o n S e ∧ ro_positive Q e o Z ∧
          (∃ v, EmittedProduct Q e o K L n m e
            (TotalReport Q e o A₁ B₁) (TotalReport Q e o A₂ B₂) v ∧
            ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
          (∀ x, (∀ v, EmittedProduct Q e o K L n m e
            (TotalReport Q e o A₁ B₁) (TotalReport Q e o A₂ B₂) v → RadialLe Q e o v x) ↔
            RadialLe Q e o Z x) ∧
          IntrinsicSum Q q C₁ e ∧ IntrinsicSum Q a C₂ e ∧
          IntrinsicSum Q t G₁ e ∧ IntrinsicSum Q b G₂ e ∧
          WindowBox Q e o y u C₁ C₂ G₁ G₂ D ∧
          WindowBox Q e o y u e e e e W ∧ WindowBox Q e o y u d d u u J ∧
          rc_count Q e o D ∧ ro_positive Q e o D ∧ rc_count Q e o W ∧ rc_count Q e o J ∧
          am_mul Q e o R R W ∧ am_mul Q e o m m J ∧ am_mul Q e o D N W ∧ am_mul Q e o D Z J ∧
          ∀ v z, IntrinsicSum Q v z e → ro_positive Q e o z →
            SpanReach Q e o v b → SpanReach Q e o v t →
            ∃ L₁ L₂ X₁ X₂ D' W' J' i j l', IntrinsicSum Q q L₁ e ∧ IntrinsicSum Q a L₂ e ∧
              IntrinsicSum Q t X₁ e ∧ IntrinsicSum Q b X₂ e ∧
              WindowBox Q e o v z L₁ L₂ X₁ X₂ D' ∧
              WindowBox Q e o v z e e e e W' ∧ WindowBox Q e o v z d d u u J' ∧
              RankRange Q e o (WindowRank Q e o v z u) i ∧
              am_mul Q e o z i u ∧ am_mul Q e o i i j ∧ am_mul Q e o j j l' ∧
              am_mul Q e o l' D D' ∧ am_mul Q e o l' W W' ∧ am_mul Q e o l' J J' ∧
              ((SameRow Q z u ∧ SameRow Q D' D ∧ SameRow Q W' W ∧ SameRow Q J' J) ∨
                (ro_less Q e o z u ∧ ro_less Q e o D D' ∧ ro_less Q e o W W' ∧ ro_less Q e o J J')) ∧
              am_mul Q e o D' N W' ∧ am_mul Q e o D' Z J' ∧
              ∀ N' Z', (∃ d' w' j', WindowBox Q e o v z L₁ L₂ X₁ X₂ d' ∧
                WindowBox Q e o v z e e e e w' ∧ WindowBox Q e o v z d d u u j' ∧
                am_mul Q e o d' N' w' ∧ am_mul Q e o d' Z' j') ↔ SameRow Q N' N ∧ SameRow Q Z' Z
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
    rc_succ (count_one w) two,roc_live w (count_one w) two,roc_next w two,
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
  obtain ⟨j',_,y,_,_,R,_,ej,yy,yu,_,cov,endpt,_,grid,_,_,gg,_⟩ :=
    thermal_four_grid w kc lp two three five cm em sh pu gu sf
  obtain ⟨_,_,top',base,all'⟩ := thermal_four_test w two three cm qt pu yu ur us bu
    mr ms ui uj um aw endpt
  have rr := am_star_axis w (rc_self w (rc_succ (count_one w) two))
  have rs := am_star_axis w (rc_self w (rc_succ (rc_succ (count_one w) two) three))
  have sq := aq_comm w (am_compose w um ms uj) rs
  have ra := aq_comm w (am_compose w um mr ui) rr
  refine ⟨x,m,z,p,T,S,q,t,a,b,h,F,G,k,l,A,N,U,V,L',R',g,u,w',y,j',R,
    peak,near,hit,mp,top,cold,tt,ss,qt,pair,band,em,sh,aw,bu,um,yu,pu,gu,cov,ej,grid,base,top',?_,
    thermal_window_at w kc lp two three five cm nm mp top cold pair tt ss yu pu grid.1 gu gg
      um sq ra aw (aq_comm w us rs) (aq_comm w ur rr) bu base top'
      (fun _ _ vz ps => (all' _ _ vz ps).2)⟩
  intro k' ck nk
  obtain ⟨v',z',vz,ps,zk,other,keep,lt⟩ :=
    thermal_window_realize w kc lp yu pu grid.1 gu ej (ro_diag w yy) ck nk
  exact ⟨v',z',vz,ps,zk,other,keep _ base,keep _ top',fun h' => ⟨lt h',ro_strict w (lt h')⟩⟩

#print axioms thermal_window_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
