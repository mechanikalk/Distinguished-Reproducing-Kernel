import ThermalUpperTest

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

/-- Compose the point with itself. The new shell is nontrivial,
    the repeated diagonal squares and the same multiplier squares. -/
theorem thermal_square_step (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (nb : ¬ SameRow Q b o) (step : WeightedStep Q e o K L a b x y q R S V)
    (row : ShellRow Q e o K L y H T E C J)
    (px : Amplitude Q e o K x o A) (av : rpow_at Q e o A a v)
    (pv : ro_positive Q e o v) (vv : am_mul Q e o v v z)
    (ve : am_mul Q e o v E R) (vc : am_mul Q e o v C S)
    (ps : ro_positive Q e o S) (sr : ro_less Q e o S R) :
    IntrinsicSum Q S V R ∧ ∃ x' y' q' r s t h u d c j, ¬ SameRow Q x' o ∧
      WeightedStep Q e o K L a b x' y' q' r s t ∧ ShellRow Q e o K L y' h u d c j ∧
      am_mul Q e o R R r ∧ am_mul Q e o S S s ∧ am_mul Q e o H H h ∧ am_mul Q e o z d r := by
  obtain ⟨_,_,sv,x',y',q',r,s,t,d₀,d₁,d₂,k₀,k₁,k₂,dd,square,rr,ss,_⟩ :=
    thermal_mixed_step w k' l' step step
  have copy := square
  obtain ⟨_,_,_,_,_,h,u,d,c,j,A',_,v',_,row',px',_,_,_,_,_,_,_,av',ve',vc',_⟩ := copy
  have aa := thermal_amp_mul w k' k₀ k₁ k₂ dd px px px'
  have mul := (rpow_product w aa av av).mp av'
  have hh := thermal_interval_join w k' l' row row row' (ro_times w pv pv mul)
    ve vc ve vc ve' vc' rr ss
  have lt := thermal_positive_product_lt w ps ps sr sr ss rr
  have nx : ¬ SameRow Q x' o := fun xo =>
    ro_strict w lt ((thermal_step_order w k' l' nb square).1 xo)
  exact ⟨sv,x',y',q',r,s,t,h,u,d,c,j,nx,square,row',rr,ss,hh,
    am_move w ve' (am_congr w mul vv am_refl am_refl) am_refl am_refl⟩

#print axioms thermal_square_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
