import ThermalJointEndpoints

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

/-- The same two cells give the finite energy identities, a
    positive entropy increment, and separation for resolved
    count pairs. The raw energy comparison needs a positive
    lower ratio. All other identities also cover the origin. -/
theorem thermal_finite_laws (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (next : ModeGeometry Q e o K L r s S y z i j B H R)
    (pt : ro_positive Q e o T) (ps : ro_real_square Q e o S)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q) (lt : ro_less Q e o S T) :
    ∃ h d U V g X₁ X₂ A₁ A₂ B₁ B₂ F a b l u m n,
      IntrinsicSum Q S h T ∧ ro_positive Q e o h ∧ IntrinsicSum Q B d A ∧
      ro_positive Q e o d ∧ am_mul Q e o T A U ∧ am_mul Q e o S B V ∧
      IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
      am_mul Q e o X₁ y x ∧ am_mul Q e o X₂ z W ∧
      RadialCell Q e o X₁ A₁ B₁ ∧ RadialCell Q e o X₂ A₂ B₂ ∧
      am_mul Q e o X₁ X₂ F ∧ am_mul Q e o F R N ∧
      IntrinsicSum Q A₁ A₂ a ∧ IntrinsicSum Q B₁ B₂ b ∧
      ro_positive Q e o a ∧ ro_positive Q e o b ∧ RadialBand Q e o F a b ∧
      am_mul Q e o S a l ∧ am_mul Q e o h B l ∧
      am_mul Q e o T b u ∧ am_mul Q e o h A u ∧
      am_mul Q e o T d m ∧ am_mul Q e o S d n ∧ IntrinsicSum Q m l g ∧ IntrinsicSum Q n u g ∧
      (∀ z c v, EndpointTrial Q e o T S l u z c v ↔ am_mul Q e o c d z ∧ am_mul Q e o c g v) ∧
      (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
      (ro_positive Q e o S →
        ∃ C Z Y k J E I m n q v p t x y, am_mul Q e o S C T ∧
          (∃ a, hs_pair Q e o true e a e a C) ∧ am_mul Q e o C C Z ∧ am_mul Q e o Z F Y ∧
          IntrinsicSum Q h h k ∧ IntrinsicSum Q g k J ∧ ro_positive Q e o J ∧
          IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧
          am_mul Q e o T E m ∧ am_mul Q e o S I n ∧ IntrinsicSum Q n J m ∧
          RadialBand Q e o Y q v ∧ am_mul Q e o T q p ∧ am_mul Q e o S v t ∧
          IntrinsicSum Q d q x ∧ IntrinsicSum Q d v y ∧ EntropyBand Q e o d Y x y ∧
          am_mul Q e o T x J ∧ am_mul Q e o S y J ∧
          (∀ z c, EndpointTrial Q e o T S p t z c J ↔ SameRow Q z d ∧ SameRow Q c e) ∧
          ∀ z c, EntropyBand Q e o d Y z c ↔
            ∃ x y i j, EntropyBand Q e o d F x y ∧ EntropyBand Q e o o Z i j ∧
              IntrinsicSum Q x i z ∧ IntrinsicSum Q y j c) ∧
      ∃ X' Y', IntrinsicSum Q d a X' ∧ IntrinsicSum Q d b Y' ∧ EntropyBand Q e o d F X' Y' ∧
        ro_positive Q e o X' ∧
        (∃ p q v w, am_mul Q e o T X' p ∧ am_mul Q e o S Y' q ∧
          am_mul Q e o h a v ∧ am_mul Q e o h b w ∧ IntrinsicSum Q g v p ∧
          IntrinsicSum Q q w g ∧ ro_less Q e o q g ∧ ro_less Q e o g p) ∧
        (∀ t v, EntropyBand Q e o A N t v ↔
          ∃ x y i j, EntropyBand Q e o d F x y ∧ EntropyBand Q e o B R i j ∧
            IntrinsicSum Q x i t ∧ IntrinsicSum Q y j v) ∧
        (∀ t v x y, EntropyBand Q e o A N t v → EntropyBand Q e o B R x y → ro_less Q e o x v) ∧
        ((∀ m, rc_count Q e o m →
            ∃ l u z t, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l z u ∧
              am_mul Q e o m z t ∧ ro_less Q e o t e) →
          (∀ m, rc_count Q e o m →
            ∃ l u z t, EntropyBand Q e o d F l u ∧ IntrinsicSum Q l z u ∧
              am_mul Q e o m z t ∧ ro_less Q e o t e) ∧
          ∀ a b x y, rc_count Q e o a → rc_count Q e o b → rc_count Q e o x →
            rc_count Q e o y → ¬ SameRow Q b o → ¬ SameRow Q y o →
            am_mul Q e o a T b → am_mul Q e o x S y →
            ∃ i j p q, EntropyBand Q e o B R i j ∧ EntropyBand Q e o A N p q ∧
              ro_less Q e o j p) := by
  obtain ⟨h,d,U,V,g,X₁,X₂,A₁,A₂,B₁,B₂,F,a,b,l,u,m,n,sh,ph,bd,pd,ta,sb,vg,pg,
    fy,fz,one,second,prod,fr,aa,bb,pa,pb,band,sa,hb,tb,ha,td,sd,ml,nu,family,fixed,raw⟩ :=
    thermal_joint_endpoints w k' l' two three first next pt ps pp pq lt
  obtain ⟨X',da⟩ := (an_group w).reversible.toProbeSum.total d a
  obtain ⟨Y',db⟩ := (an_group w).reversible.toProbeSum.total d b
  have direct : EntropyBand Q e o d F X' Y' := ⟨a,b,band,da,db⟩
  have px := ro_rise w pd.1 pa da
  obtain ⟨_,_,⟨p',_,fp,_⟩,_⟩ := thermal_band_edges w band
  have fform : ∃ x, hs_pair Q e o true e x e x F := ⟨p',fp⟩
  obtain ⟨_,_,_,_,_,_,_,_,rform,_⟩ := thermal_geometry_read w next
  refine ⟨h,d,U,V,g,X₁,X₂,A₁,A₂,B₁,B₂,F,a,b,l,u,m,n,sh,ph,bd,pd,ta,sb,vg,pg,fy,fz,
    one,second,prod,fr,aa,bb,pa,pb,band,sa,hb,tb,ha,td,sd,ml,nu,family,fixed,raw,
    X',Y',da,db,direct,px,thermal_change_errors w sh ph pa pb sa tb td sd ml nu da db,
    fun _ _ => thermal_entropy_cut w bd fr fform rform,
    fun _ _ _ _ hot cold => thermal_entropy_order w bd fr fform rform direct px hot cold,?_⟩
  intro prec
  refine ⟨fun m cm => thermal_cut_precision w cm bd fr fform rform (prec m cm),?_⟩
  intro a' b' x' y' ca cb cx cy nb ny atb xsy
  have pos : ro_positive Q e o S := ⟨ps,fun so => ny ((am_zero w xsy).mpr (.inr so))⟩
  have step := thermal_step_visible w two next pos ph sa hb
  have hx := ro_trans w step (show ro_less Q e o a X' from ⟨d,pd,an_swap w da⟩)
  obtain ⟨j',v,_,cm,pm,mh,ev⟩ := thermal_count_step w ca cb cx cy nb ny atb xsy sh ph
  exact thermal_entropy_apart w bd fr fform rform direct hx cm pm mh ev (prec j' cm)

#print axioms thermal_finite_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
