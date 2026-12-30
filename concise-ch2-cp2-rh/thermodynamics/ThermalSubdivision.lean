import ThermalWeightPair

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

/-- Read an interval by measuring a quotient shell and transporting
    its increments through the inner shell. No endpoint subtraction,
    positivity or subdivision rule occurs in this definition. -/
def ShellWeight (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (Y B h d j H g : X) : Prop :=
  ∃ y k v a b i p q m n, ShellRow Q e o K L y k v a b i ∧ am_mul Q e o h k H ∧
    StepLoss Q e o a b Y B p q ∧ am_mul Q e o d p m ∧ am_mul Q e o j q n ∧ IntrinsicSum Q m n g

/-- Any quotient representative yields the same endpoint difference. -/
theorem thermal_weight_end (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (row : ShellRow Q e o K L x h t d c j) (row' : ShellRow Q e o K L z H T E C J)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o E C Y B G N)
    (weight : ShellWeight Q e o K L Y B h d j H g) : IntrinsicSum Q A g G := by
  obtain ⟨y,k,v,a,b,i,p,q,m,n,next,hk,loss,dp,jq,mn⟩ := weight
  obtain ⟨_,_,_,_,_,_,joined,hk',_,da,cb,_⟩ := thermal_step w k' l' row next
  obtain ⟨_,_,_,_,_,_,dp',jq',_,mn',ag,_,prod⟩ :=
    thermal_loss_product w (thermal_coefficients w k' l' row).2.2.2 da cb first loss
  have gg := (an_group w).single ((ag_rows w (am_congr w dp' dp am_refl am_refl)
    (am_congr w jq' jq am_refl am_refl) am_refl).mp mn') mn
  have endpt := (thermal_same_shell w k' l' joined row' prod last
    (am_congr w hk' hk am_refl am_refl)).1
  exact (ag_rows w am_refl gg endpt).mp ag

/-- Every strict interval admits a positive weight. The endpoint
    test is exact, including all representatives of this weight. -/
theorem thermal_weight_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h t d c j) (row' : ShellRow Q e o K L z H T E C J)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o E C Y B G N)
    (lt : ro_less Q e o h H) :
    (∃ g, ro_positive Q e o g ∧ ShellWeight Q e o K L Y B h d j H g ∧
      ∀ g', ShellWeight Q e o K L Y B h d j H g' ↔ SameRow Q g' g) ∧
    ∀ g, ShellWeight Q e o K L Y B h d j H g ↔ IntrinsicSum Q A g G := by
  obtain ⟨y,k,v,a,b,i,p,q,m,n,_,g,next,_,hk,loss,dp,jq,_,mn,ag,_,pg,_⟩ :=
    thermal_interval w k' l' two three eu sy rb row row' first last lt
  have iff : ∀ g', ShellWeight Q e o K L Y B h d j H g' ↔ SameRow Q g' g := by
    intro g'
    constructor
    · exact fun w' => (an_group w).cancel (thermal_weight_end w k' l' row row' first last w') ag am_refl
    exact fun eq => ⟨y,k,v,a,b,i,p,q,m,n,next,hk,loss,dp,jq,
      (ag_rows w am_refl am_refl (am_rev eq)).mp mn⟩
  exact ⟨⟨g,pg,(iff g).mpr am_refl,iff⟩,fun g' => ⟨thermal_weight_end w k' l' row row' first last,
    fun ag' => (iff g').mpr ((an_group w).cancel ag' ag am_refl)⟩⟩

/-- Any inner cut preserves the weight for every pair of measured parts. -/
theorem thermal_subdivision (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (row : ShellRow Q e o K L x h t d c j) (mid : ShellRow Q e o K L y k v a b i)
    (row' : ShellRow Q e o K L z H T E C J)
    (hk : ro_less Q e o h k) (kh : ro_less Q e o k H)
    (left : ShellWeight Q e o K L Y B h d j k p)
    (right : ShellWeight Q e o K L Y B k a i H q) :
    ∀ g, ShellWeight Q e o K L Y B h d j H g ↔ IntrinsicSum Q p q g := by
  obtain ⟨_,_,_,_,first,_⟩ := thermal_raw_shell w k' l' two three eu sy rb row
  obtain ⟨_,_,_,_,middle,_⟩ := thermal_raw_shell w k' l' two three eu sy rb mid
  obtain ⟨_,_,_,_,last,_⟩ := thermal_raw_shell w k' l' two three eu sy rb row'
  have ap := thermal_weight_end w k' l' row mid first middle left
  have bq := thermal_weight_end w k' l' mid row' middle last right
  have whole := (thermal_weight_iff w k' l' two three eu sy rb row row' first last
    (ro_trans w hk kh)).2
  intro g
  exact (whole g).trans ⟨fun ag => an_swap w (az_difference w bq ag ap),
    fun pq => az_rotate w ap pq bq⟩

/-- The first output and the product of its shell with itself
    give a concrete interior cut with two strictly positive parts. -/
theorem thermal_first_cut (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u) :
    ∃ h t d c j z H T E C J p q g, ShellRow Q e o K L o e e e e o ∧
      ShellRow Q e o K L e h t d c j ∧ ShellRow Q e o K L z H T E C J ∧
      am_mul Q e o h h H ∧ ro_less Q e o e h ∧ ro_less Q e o h H ∧
      ShellWeight Q e o K L Y B e e o h p ∧ ShellWeight Q e o K L Y B h d j H q ∧
      ShellWeight Q e o K L Y B e e o H g ∧ ro_positive Q e o p ∧ ro_positive Q e o q ∧
      ro_positive Q e o g ∧ IntrinsicSum Q p q g := by
  have row := (thermal_identity w k' l').1
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 e
  obtain ⟨h,t,c,j,mid,_⟩ := thermal_probe w k' l' kd
  obtain ⟨z,H,T,E,C,J,last,hh,_⟩ := thermal_step w k' l' mid mid
  obtain ⟨v,ee,_⟩ := ap_total w e e
  have ev := (shell_equations (m:=o) w ee).1.mp mid.1
  have eh : ro_less Q e o e h := ⟨v,⟨ro_diag w ee,
    fun zero => am_one_live w ((ah_anisotropic w ee).mp zero)⟩,ev⟩
  have high := (ro_dilate w (compact_positive w mid.1) (am_one_right w (ad_axis w hh)) hh).mp eh
  obtain ⟨_,_,_,_,one,_⟩ := thermal_raw_shell w k' l' two three eu sy rb row
  obtain ⟨_,_,_,_,second,_⟩ := thermal_raw_shell w k' l' two three eu sy rb mid
  obtain ⟨_,_,_,_,third,_⟩ := thermal_raw_shell w k' l' two three eu sy rb last
  obtain ⟨p,pp,left,_⟩ := (thermal_weight_iff w k' l' two three eu sy rb row mid one second eh).1
  obtain ⟨q,pq,right,_⟩ := (thermal_weight_iff w k' l' two three eu sy rb mid last second third high).1
  obtain ⟨g,pg,whole,_⟩ := (thermal_weight_iff w k' l' two three eu sy rb row last one third
    (ro_trans w eh high)).1
  exact ⟨h,t,d,c,j,z,H,T,E,C,J,p,q,g,row,mid,last,hh,eh,high,left,right,whole,pp,pq,pg,
    (thermal_subdivision w k' l' two three eu sy rb row mid last eh high left right g).mp whole⟩

#print axioms ShellWeight
#print axioms thermal_weight_end
#print axioms thermal_weight_iff
#print axioms thermal_subdivision
#print axioms thermal_first_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
