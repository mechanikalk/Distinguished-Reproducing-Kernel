import RHPolarSelection
import ThermalContactLater
import ThermalContactResponse
import ThermalContactCofinal
import ThermalContactPrecision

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

/-- The nearest contact of the entire retained collection is the
    metric determinant at the preceding peak. Its two-mode ratio
    decreases by exactly the increase in the outer ratio. The
    contact returns the blank on the full partner table at every
    positive count. No assertion of a physical transition is used. -/
theorem thermal_contact_cooling (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ (o : X) (K L : X → X → X → Prop),
    Origin Q o ∧ rax_solution Q e K L ∧
    let result := ∃ f r s k, IntrinsicSum Q e e r ∧ IntrinsicSum Q r e s ∧
      IntrinsicSum Q r s k ∧ rc_count Q e o e ∧ ¬ SameRow Q e o ∧
      (K o o e ∧ ∀ x y, (L x y o ↔ Q x y) ∧
        (Q x y → (¬ (rball Q e o x ∧ rball Q e o y)) ∧ ∀ a, K x y a ↔ K e e a)) ∧
      (∀ p S T, PeakRatio Q e o K L r s p S → PeakRatio Q e o K L r s p T → SameRow Q T S) ∧
      ((∀ g, ro_positive Q e o g →
        ∃ n V' y z t v, ¬ SameRow Q n o ∧
          RetentionAfter Q e o K L (SameRow Q o) n V' ∧
          V' y ∧ Q y z ∧ ap_value Q e o z z t ∧
          am_mul Q e o g t v ∧ ro_less Q e o v e) ↔
      ∀ g, ro_positive Q e o g → ∃ n, rc_count Q e o n ∧ ro_less Q e o g n) ∧
      (∀ g, rc_count Q e o g → ¬ SameRow Q g o →
        ∃ B n, am_mul Q e o g k B ∧ IntrinsicSum Q B e n ∧
          rc_count Q e o n ∧ ¬ SameRow Q n o ∧
          ∀ j, rc_count Q e o j → RadialLe Q e o n j →
            ∃ V' d m u p S x W i l A G N H F z C D' E,
              RetentionAfter Q e o K L (SameRow Q o) j V' ∧ RadiusPeak Q e o V' d m ∧
              NearestContact Q e o V' u p ∧ Q d u ∧ L d u o ∧
              PeakRatio Q e o K L r s p S ∧ ro_positive Q e o S ∧
              ModeGeometry Q e o K L r s S x W i l A G N ∧ SameRow Q i p ∧
              IntrinsicSum Q e H N ∧ am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧
              am_mul Q e o m z k ∧ am_mul Q e o g A C ∧ am_mul Q e o g H D' ∧
              am_mul Q e o g z E ∧ ro_positive Q e o C ∧ ro_less Q e o C D' ∧
              ro_less Q e o D' E ∧ ro_less Q e o E e) ∧
      (∀ m p, rc_count Q e o m → ¬ SameRow Q m o → am_mul Q e o m p e →
        ∃ h a T S v t x W i j A G N H F z,
          IntrinsicSum Q m e h ∧ IntrinsicSum Q h h a ∧ rc_count Q e o a ∧
          am_mul Q e o a T m ∧ am_mul Q e o a S e ∧
          PeakRatio Q e o K L r s m T ∧ PeakRatio Q e o K L r s p S ∧
          ro_positive Q e o T ∧ ro_positive Q e o S ∧
          IntrinsicSum Q T T v ∧ IntrinsicSum Q S S t ∧ IntrinsicSum Q v t e ∧
          (SameRow Q S T ↔ SameRow Q m e) ∧ (ro_less Q e o S T ↔ ro_less Q e o e m) ∧
          ModeGeometry Q e o K L r s S x W i j A G N ∧ SameRow Q i p ∧
          ro_positive Q e o i ∧ ro_positive Q e o j ∧
          IntrinsicSum Q e H N ∧ am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧
          am_mul Q e o m z k ∧
          (∀ g, rc_count Q e o g →
            ∃ l u z' t', EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z' u ∧
              am_mul Q e o g z' t' ∧ ro_less Q e o t' e) ∧
          (∀ y x, K y y x → ∃ d j p q t l A B C E,
            K x x d ∧ ResponseShell Q e o L d j ∧ Amplitude Q e o K x o p ∧
            hs_read Q e o true e x e o q t ∧ rpow_at Q e o d m l ∧
            rpow_at Q e o p a A ∧ am_mul Q e o j A B ∧ am_mul Q e o l B q ∧
            am_mul Q e o m A C ∧ am_mul Q e o m B E ∧
            ro_positive Q e o C ∧ ro_less Q e o C e ∧
            ro_positive Q e o E ∧ ro_less Q e o E q ∧ ro_less Q e o q e) ∧
          ∀ g, ro_positive Q e o g →
            ∃ C D' E B, am_mul Q e o g A C ∧ am_mul Q e o g H D' ∧
              am_mul Q e o g z E ∧ am_mul Q e o g k B ∧ ro_positive Q e o C ∧
              ro_less Q e o C D' ∧ ro_less Q e o D' E ∧
              (ro_less Q e o E e ↔ ro_less Q e o B m) ∧
              (SameRow Q E e ↔ SameRow Q B m) ∧ (ro_less Q e o e E ↔ ro_less Q e o m B)) ∧
      ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
        (∃ V', RetentionAfter Q e o K L (SameRow Q o) n V') ∧
        ∀ V', RetentionAfter Q e o K L (SameRow Q o) n V' →
          ∃ x d m u t₀, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ RadialLe Q e o n m ∧
            K x x d ∧ RadiusPeak Q e o V' d m ∧ am_mul Q e o d d m ∧
            PlaneDet Q e o f (ChartMetric Q e o true x x) u ∧
            PlaneDet Q e o f (FirstResponse Q e o true x x) u ∧
            (∃ v, Amplitude Q e o K x o v ∧ am_mul Q e o v v u) ∧
            am_mul Q e o d u e ∧ am_mul Q e o u u t₀ ∧ am_mul Q e o m t₀ e ∧
            ro_positive Q e o t₀ ∧ Q d u ∧ L d u o ∧
            NearestContact Q e o V' u t₀ ∧
            (∀ z t, NearestContact Q e o V' z t → SameRow Q z u ∧ SameRow Q t t₀) ∧
            (∀ y, V' y → (Q y u ↔ SameRow Q y d)) ∧
            ∀ j, rc_count Q e o j → ¬ SameRow Q j o →
              ∃ c W' y l z v, IntrinsicSum Q n j c ∧
                RetentionAfter Q e o K L V' j W' ∧ RetentionAfter Q e o K L (SameRow Q o) c W' ∧
                (∀ y, V' y → W' y) ∧ RadiusPeak Q e o W' y l ∧ ro_less Q e o m l ∧
                NearestContact Q e o W' z v ∧ Q y z ∧ L y z o ∧ am_mul Q e o l v e ∧
                (∀ b, V' b → ¬ Q b z) ∧
                ∃ C₁ C₂ S T y z i j B H R x W p q A G N,
                PeakRatio Q e o K L r s m C₁ ∧ PeakRatio Q e o K L r s l C₂ ∧
                PeakRatio Q e o K L r s t₀ T ∧ PeakRatio Q e o K L r s v S ∧
                ro_less Q e o v t₀ ∧ ro_less Q e o C₁ C₂ ∧
                ro_positive Q e o S ∧ ro_less Q e o S T ∧
                ModeGeometry Q e o K L r s S y z i j B H R ∧ SameRow Q i v ∧
                ModeGeometry Q e o K L r s T x W p q A G N ∧ SameRow Q p t₀ ∧
                (∀ t₀ v x y, EntropyBand Q e o A N t₀ v → EntropyBand Q e o B R x y →
                  ro_less Q e o x v) ∧
                (∃ i j p q, EntropyBand Q e o B R i j ∧ EntropyBand Q e o A N p q ∧
                  ro_less Q e o j p) ∧
                ∃ h d U V g F a b l u J Z E I C D' Y X₁ X₂,
                  IntrinsicSum Q S h T ∧ IntrinsicSum Q C₁ h C₂ ∧ ro_positive Q e o h ∧ IntrinsicSum Q B d A ∧
                  am_mul Q e o T A U ∧ am_mul Q e o S B V ∧ IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
                  am_mul Q e o F R N ∧ RadialBand Q e o F a b ∧ am_mul Q e o S a l ∧ am_mul Q e o T b u ∧
                  (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
                  IntrinsicSum Q h h Z ∧ IntrinsicSum Q g Z J ∧ ro_positive Q e o J ∧
                  IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧ am_mul Q e o T E C ∧
                  am_mul Q e o S I D' ∧ IntrinsicSum Q D' J C ∧
                  EntropyBand Q e o d Y X₁ X₂ ∧ am_mul Q e o T X₁ J ∧ am_mul Q e o S X₂ J
    result ∧ hs_member K L result := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,_,_,ra_origin w,sol,?_⟩
  intro result
  suffices out : result from ⟨out,(hs_member_rule sol _).mp out⟩
  obtain ⟨r,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨s,three⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨k,five⟩ := (an_group w).reversible.toProbeSum.total r s
  refine ⟨f,r,s,k,two,three,five,count_one w,am_one_live w,thermal_contact_cell w ee k' l',
    fun _ _ _ first => thermal_peak_ratio_unique w first,thermal_contact_cofinal w ee k' l',
    thermal_contact_precision w ee k' l' two three five,?_,?_⟩
  · intro m p cm nm mp
    obtain ⟨h,a,T,S,v,t,x,W,i,j,A,G,N,H,F,z,mh,hh,ca,atm,ase,top,near,pt,ps,tt,ss,vt,
      eq,lt,geo,ip,pi,pj,en,rf,fh,mz,prec,gain⟩ := thermal_contact_fit w k' l' two three five cm nm mp
    exact ⟨h,a,T,S,v,t,x,W,i,j,A,G,N,H,F,z,mh,hh,ca,atm,ase,top,near,pt,ps,tt,ss,vt,
      eq,lt,geo,ip,pi,pj,en,rf,fh,mz,prec,thermal_contact_response w k' l' cm nm mh hh,gain⟩
  intro n cn nz
  refine ⟨thermal_retention_exists _ _ (SameRow Q o) cn,?_⟩
  intro V' run
  obtain ⟨x,d,m,u,p,cm,nm,le,xd,top,dd,metric,first,amp,du,uu,mp,pp,hit,blank,least,only,touch⟩ :=
    thermal_retained_contact w ee k' l' nz run
  exact ⟨x,d,m,u,p,cm,nm,le,xd,top,dd,metric,first,amp,du,uu,mp,pp,hit,blank,least,only,touch,
    thermal_contact_later w ee k' l' two three five nz run top least mp⟩

#print axioms thermal_contact_cooling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
