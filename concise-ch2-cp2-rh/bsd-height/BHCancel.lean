import BHCPrime
import BHCParity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}

variable {g h A B C E F G H J L N R S T U V W Y Z : X}

/-- Every odd divisor of the numerator is coprime to the denominator. -/
theorem bhc_coprime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (form : BHForm Q e o q a b A B C) (num : BHNum Q e o k A B N)
    (ab : am_mul Q e o a b l) (lc : am_mul Q e o l C m) (nt : am_mul Q e o n m t)
    (div : CountDvd Q e o z N) (odd : ¬ CountDvd Q e o n z) :
    CountCoprime Q e o t z := by
  intro g hg gt gz
  rcases hs_row_cases w g e with ge|ne
  · exact ge
  have ng : ¬ SameRow Q g o := fun go' =>
    odd (cd_trans w (cd_zero w (rc_succ (count_one w) two) go') gz)
  obtain ⟨p,hp,pg⟩ := count_prime_factor w hg ng ne
  have pz := cd_trans w pg gz
  refine False.elim (bhc_common w two en nn qj form num ab lc nt hp (cd_trans w pz div)
    (cd_trans w pg gt) ?_)
  rintro ⟨u,hu,pu⟩
  have ue := (factor_two w hp.1 hu two pu).resolve_left hp.2.2.1
  have pn := am_congr w (am_one_right w (cd_axis w hp.1)) pu am_refl (am_rev ue)
  exact odd (cd_move w pz pn am_refl)

/-- A count clearing the tangent reading must absorb its full
    denominator, with only a factor of four available for cancellation
    when the input numerator is even. -/
theorem bh_cancel (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k)
    (form : BHForm Q e o q a b A B C) (num : BHNum Q e o k A B N)
    (ab : am_mul Q e o a b l) (lc : am_mul Q e o l C m) (nt : am_mul Q e o n m t)
    (hd : rc_count Q e o d) (dw : am_mul Q e o d N Y) (dv : CountDvd Q e o t Y) :
    CountDvd Q e o t d ∨
      (CountDvd Q e o n a ∧ ∃ v, am_mul Q e o j d v ∧ CountDvd Q e o t v) := by
  have hn := rc_succ (count_one w) two
  have hl := count_mul w form.1 form.2.1 ab
  have ht := count_mul w hn (count_mul w hl form.2.2.1 lc) nt
  rcases bhc_parity w two en nn qj form num with odd|⟨na,z,hz,jz,free⟩
  · have hN : rc_count Q e o N := by
      obtain ⟨_,_,_,_,_,_,gap⟩ := num
      exact gap.1
    have cop := bhc_coprime w two en nn qj form num ab lc nt (cd_self w hN) odd
    exact .inl (bf_count_cancel w ht hN hd cop (aq_comm w dw (cd_axis w hN)) dv)
  have cop := bhc_coprime w two en nn qj form num ab lc nt ⟨j,count_mul w hn hn nn,
    aq_comm w jz (cd_axis w hz)⟩ free
  obtain ⟨v,hv,jd⟩ := cd_mul w (count_mul w hn hn nn) hd
  have vz := am_compose w (aq_comm w jd (cd_axis w hd)) jz dw
  exact .inr ⟨na,v,jd,bf_count_cancel w ht hz hv cop (aq_comm w vz (cd_axis w hz)) dv⟩

#print axioms bhc_coprime
#print axioms bh_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
