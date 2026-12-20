import ThermalInterval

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

/-- Compare two orders of application to a trial increment (A,F).
    After the measured step, the unit coefficient is
    (nF-kA,n-lF). In the other order it is (Vn,Sn).
    Neither the trial totals nor their losses occur in the test. -/
def WidthExchange (Q : X → X → Prop) (e o k l n S V A F : X) : Prop :=
  ∃ p q r s t, am_mul Q e o k A p ∧ am_mul Q e o n V q ∧ am_mul Q e o n F r ∧
    am_mul Q e o l F s ∧ am_mul Q e o n S t ∧ IntrinsicSum Q p q r ∧ IntrinsicSum Q s t n

/-- Every calibrated loss gives the same result in both orders. -/
theorem thermal_exchange_loss (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (sv : IntrinsicSum Q S V R) (kn : IntrinsicSum Q k n l)
    (ky : am_mul Q e o k Y n) (lb : am_mul Q e o l B n)
    (loss : StepLoss Q e o R S Y B A F) :
    WidthExchange Q e o k l n S V A F := by
  obtain ⟨x,y,i,ry,sb,yf,af,xi⟩ := loss
  have rk := ad_axis w ky
  obtain ⟨p,ka,_⟩ := am_total w rk A
  obtain ⟨q,nv,_⟩ := am_total w rn V
  obtain ⟨r,nf,_⟩ := am_total w rn F
  obtain ⟨s,lf,_⟩ := am_total w (ad_axis w lb) F
  obtain ⟨t,ns,_⟩ := am_total w rn S
  obtain ⟨u,nr,_⟩ := am_total w rn R
  obtain ⟨v,ki,_⟩ := am_total w rk i
  obtain ⟨g,kf,_⟩ := am_total w rk F
  have ts := ag_distrib w yf (raq_cross w sb lb (aq_comm w ns (ad_axis w sb))) lf lb
  have uv := ag_distrib w xi (raq_cross w ry ky (aq_comm w nr (ad_axis w ry))) ki ky
  have tq := ag_distrib w sv ns nv nr
  have vq := az_difference w uv ts tq
  have gp := ag_distrib w (an_swap w af) kf ka ki
  have gr := ad_right w (an_group w) kn kf nf lf
  exact ⟨p,q,r,s,t,ka,nv,nf,lf,ns,an_swap w (az_difference w vq gr gp),an_swap w ts⟩

/-- A single finite step already fixes the increments through this
    order comparison once both measured rates are nonzero. -/
theorem thermal_exchange_unique (w : rw_marked Q e o f M D P)
    (nk : ¬ SameRow Q k o) (nl : ¬ SameRow Q l o)
    (first : WidthExchange Q e o k l n S V A F)
    (second : WidthExchange Q e o k l n S V a b) :
    SameRow Q A a ∧ SameRow Q F b := by
  obtain ⟨p,q,r,s,t,ka,nv,nf,lf,ns,pq,st⟩ := first
  obtain ⟨p',q',r',s',t',ka',nv',nb,lb,ns',pq',st'⟩ := second
  have tt := am_congr w ns ns' am_refl am_refl
  have ss := (an_group w).cancel
    ((ag_rows w tt am_refl am_refl).mp (an_swap w st)) (an_swap w st') am_refl
  have fb := (am_cancel w nl lf lb).mpr ss
  have rr := am_congr w nf nb am_refl fb
  have qq := am_congr w nv nv' am_refl am_refl
  have pp := (an_group w).cancel
    ((ag_rows w qq am_refl rr).mp (an_swap w pq)) (an_swap w pq') am_refl
  exact ⟨(am_cancel w nk ka ka').mpr pp,fb⟩

theorem thermal_exchange_test (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (sv : IntrinsicSum Q S V R) (kn : IntrinsicSum Q k n l)
    (ky : am_mul Q e o k Y n) (lb : am_mul Q e o l B n)
    (loss : StepLoss Q e o R S Y B A F) :
    WidthExchange Q e o k l n S V A F ∧
    ∀ a b, WidthExchange Q e o k l n S V a b → SameRow Q a A ∧ SameRow Q b F := by
  have nk : ¬ SameRow Q k o := fun zero => pn.2 ((am_zero w ky).mpr (.inl zero))
  have nl : ¬ SameRow Q l o := fun zero => pn.2 ((am_zero w lb).mpr (.inl zero))
  have ok := thermal_exchange_loss w (am_star_axis w (ro_self w pn.1)) sv kn ky lb loss
  exact ⟨ok,fun _ _ other => thermal_exchange_unique w nk nl other ok⟩

#print axioms WidthExchange
#print axioms thermal_exchange_loss
#print axioms thermal_exchange_unique
#print axioms thermal_exchange_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
