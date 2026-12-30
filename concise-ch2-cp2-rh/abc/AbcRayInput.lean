import AbcRayDivisors

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B C E F H L V Y : X}

/-- One divisor of the least input also divides every passing
    input. The test on its divisors keeps all prime powers. -/
def AbcRayLarge (Q : X → X → Prop) (e o E V j c : X) : Prop :=
  ∃ Y L b, rc_count Q e o Y ∧ Within Q e o c Y ∧ rpow_at Q e o Y E L ∧
    rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ Smaller Q e o L b ∧
    (∀ a, rc_count Q e o a → CountDvd Q e o a b → CongruentCount Q e o V a e) ∧
    ∀ x, rc_count Q e o x → AbcFirstPass Q e o j Y x → CountDvd Q e o b x

/-- If B divides x², then B divides gcd(B,x)². Taking this gcd
    preserves all the constraints on the primes of B. -/
theorem abc_ray_input (w : rw_marked Q e o f M D P)
    (hE : rc_count Q e o E) (EE : IntrinsicSum Q E E F) (hj : rc_count Q e o j)
    (hY : rc_count Q e o Y) (cY : Within Q e o c Y) (YF : rpow_at Q e o Y F H)
    (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o) (HB : Smaller Q e o H B)
    (all : ∀ a, rc_count Q e o a → CountDvd Q e o a B → CongruentCount Q e o V a e)
    (forced : ∀ X', rc_count Q e o X' → AbcFirstBand Q e o j u Y X' → CountDvd Q e o B X') :
    AbcRayLarge Q e o E V j c := by
  obtain ⟨x,first⟩ := abc_first_exists w hj hY
  have hx := first.1
  have nx := first.2.1
  obtain ⟨X',xx,pass⟩ := (first.2.2 x hx).mpr (cd_self w hx)
  have BX := forced X' (count_mul w hx hx xx) (fun i hi _ => pass i hi)
  obtain ⟨b,gcd⟩ := count_gcd w hB hx
  have hb := gcd.1
  have nb : ¬ SameRow Q b o := by
    obtain ⟨_,_,mul⟩ := gcd.2.1
    exact fun bo => nB ((am_zero w mul).mpr (.inl bo))
  obtain ⟨t,_,BB⟩ := cd_mul w hB hB
  obtain ⟨g,_,bb⟩ := cd_mul w hb hb
  have Bg := count_greatest w (abc_first_gcd w hB nB hx nx gcd BB xx bb) hB
    (show CountDvd Q e o B t from ⟨B,hB,BB⟩) BX
  obtain ⟨L,_,YL,_⟩ := rpow_total w (cd_axis w hY) hE
  have hL := abc_power_count w hY YL
  have LL := (rpow_add_iff w YL YL EE).mp YF
  refine ⟨Y,L,b,hY,cY,YL,hb,nb,(abc_order w hb hL).resolve_left ?_,
    fun _ ha ab => all _ ha (cd_trans w ab gcd.2.1),
    fun _ ht test => cd_trans w gcd.2.2.1 ((first.2.2 _ ht).mp test)⟩
  intro bL
  exact read_no_back w HB (within_trans w (divisor_within w hB (aq_live w bb nb nb) Bg)
    (abc_mul_mono w hb hL bL bL bb LL))

#print axioms AbcRayLarge
#print axioms abc_ray_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
