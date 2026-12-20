import ThermalTotals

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

/-- For a fixed pair of trial totals the lower loss is B-SB.
    The sum of the upper and lower losses is Y-RY. -/
def StepLoss (Q : X → X → Prop) (e o R S Y B A F : X) : Prop :=
  ∃ r s i, am_mul Q e o R Y r ∧ am_mul Q e o S B s ∧
    IntrinsicSum Q s F B ∧ IntrinsicSum Q A F i ∧ IntrinsicSum Q r i Y

theorem thermal_step_loss (w : rw_marked Q e o f M D P)
    (rr : Aligned Q e R) (rs : Aligned Q e S) (Y B : X) :
    ∃ A F, StepLoss Q e o R S Y B A F ∧
      ∀ a b, StepLoss Q e o R S Y B a b → SameRow Q a A ∧ SameRow Q b F := by
  obtain ⟨r,ry,_⟩ := am_total w rr Y
  obtain ⟨s,sb,_⟩ := am_total w rs B
  obtain ⟨i,ri⟩ := (an_group w).reversible.onto r Y
  obtain ⟨F,sf⟩ := (an_group w).reversible.onto s B
  obtain ⟨A,fa⟩ := (an_group w).reversible.onto F i
  refine ⟨A,F,⟨r,s,i,ry,sb,sf,an_swap w fa,ri⟩,?_⟩
  rintro a b ⟨p,t,j,py,tb,tb',ab,pj⟩
  have bf := (an_group w).cancel ((ag_rows w (am_congr w tb sb am_refl am_refl)
    am_refl am_refl).mp tb') sf am_refl
  have ji := (an_group w).cancel ((ag_rows w (am_congr w py ry am_refl am_refl)
    am_refl am_refl).mp pj) ri am_refl
  exact ⟨(an_group w).cancel ((ag_rows w bf am_refl ji).mp (an_swap w ab)) fa am_refl,bf⟩

/-- Transport a single loss by a preceding multiplier. -/
theorem thermal_transport_loss (w : rw_marked Q e o f M D P)
    (rr : am_mul Q e o R r t)
    (ry : am_mul Q e o R Y p) (pi : IntrinsicSum Q p i Y)
    (ry' : am_mul Q e o r Y q) (qj : IntrinsicSum Q q j Y)
    (rj : am_mul Q e o R j v) (iv : IntrinsicSum Q i v k) :
    ∃ z, am_mul Q e o t Y z ∧ IntrinsicSum Q z k Y := by
  obtain ⟨z,rq,_⟩ := am_total w (ad_axis w ry) q
  exact ⟨z,am_compose w rr ry' rq,az_rotate w (ag_distrib w qj rq rj ry) (an_swap w iv) pi⟩

/-- The loss over a product is the first loss plus the transported
    second loss. The transfer into the upper component is V times
    the second lower loss. -/
theorem thermal_loss_product (w : rw_marked Q e o f M D P)
    (sv : IntrinsicSum Q S V R) (rr : am_mul Q e o R r t) (ss : am_mul Q e o S s u)
    (one : StepLoss Q e o R S Y B A F) (two : StepLoss Q e o r s Y B a b) :
    ∃ C G x y z h, am_mul Q e o R a x ∧ am_mul Q e o V b y ∧ am_mul Q e o S b z ∧
      IntrinsicSum Q x y h ∧ IntrinsicSum Q A h C ∧ IntrinsicSum Q F z G ∧
      StepLoss Q e o t u Y B C G := by
  obtain ⟨p,q,i,ry,sb,qf,af,pi⟩ := one
  obtain ⟨p',q',j,ry',sb',qb,ab,pj⟩ := two
  have rr' := ad_axis w rr
  have rs := ad_axis w ss
  obtain ⟨x,rx,_⟩ := am_total w rr' a
  obtain ⟨y,vy,_⟩ := am_total w (az_diff_axis w rs rr' sv) b
  obtain ⟨z,sz,_⟩ := am_total w rs b
  obtain ⟨h,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨C,ah⟩ := (an_group w).reversible.toProbeSum.total A h
  obtain ⟨G,fz⟩ := (an_group w).reversible.toProbeSum.total F z
  obtain ⟨d,rb,_⟩ := am_total w rr' b
  obtain ⟨v,rj,_⟩ := am_total w rr' j
  obtain ⟨k,iv⟩ := (an_group w).reversible.toProbeSum.total i v
  have zy := ad_right w (an_group w) sv sz vy rb
  have hz := an_swap w (az_rotate w zy (an_swap w xy) (an_swap w (ag_distrib w ab rx rb rj)))
  obtain ⟨l,ty,lk⟩ := thermal_transport_loss w rr ry pi ry' pj rj iv
  obtain ⟨m,ub,mg⟩ := thermal_transport_loss w ss sb qf sb' qb sz fz
  exact ⟨C,G,x,y,z,h,rx,vy,sz,xy,ah,fz,l,m,k,ty,ub,mg,raq_medial w af hz ah fz iv,lk⟩

#print axioms StepLoss
#print axioms thermal_step_loss
#print axioms thermal_transport_loss
#print axioms thermal_loss_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
