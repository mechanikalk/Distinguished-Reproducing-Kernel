import BSimOrd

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Fix the signs once. The positive sign has a reduced clearing
    with nonnegative numerator. The opposite sign is read at c. -/
theorem bsim_fraction (w : rw_marked Q e o f M D P) (pt : BULive Q e o A B x) :
    ∃ y z d u, BUPoint Q e o A B x y ∧ BUPoint Q e o A B x z ∧ IntrinsicSum Q y z o ∧
      rc_count Q e o d ∧ ¬ SameRow Q d o ∧ rc_count Q e o u ∧
      CountCoprime Q e o u d ∧ am_mul Q e o d y u := by
  obtain ⟨a,pa⟩ := pt
  have pos : ∃ y, BUPoint Q e o A B x y ∧ ro_real_square Q e o y := by
    rcases rr_sign w (zr_real w pa.2.1) with ha|⟨b,hb,ab⟩
    · exact ⟨a,pa,ha⟩
    exact ⟨b,bcu_reverse w pa ab,hb⟩
  obtain ⟨y,py,hy⟩ := pos
  obtain ⟨u,d,hu,hd,nd,cop,dy⟩ := bf_count_reduce w py.2.1 hy
  obtain ⟨z,neg,_⟩ := (an_group w).inverse y
  exact ⟨y,z,d,u,py,bcu_reverse w py neg,neg,hd,nd,hu,cop,dy⟩

/-- For y = u/d and z = -y the primes reading z at c are exactly
    the divisors of d c + u. At a pole no such divisor is possible.
    Every prime divisor also reads the abscissa of this very point. -/
theorem bsim_factor (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (poles : ∀ p, CountPrime Q e o p → CountDvd Q e o p t → BPoAt Q e o p p x)
    (point : BUPoint Q e o A B x y) (neg : IntrinsicSum Q y z o)
    (hd : rc_count Q e o d) (hu : rc_count Q e o u)
    (cop : CountCoprime Q e o u d) (dy : am_mul Q e o d y u)
    (hc : rc_count Q e o c) (dc : am_mul Q e o d c v) (vu : IntrinsicSum Q v u m)
    (hp : CountPrime Q e o p) :
    (CountDvd Q e o p m ↔ BVAt Q e o p z c) ∧
      (CountDvd Q e o p m → ¬ CountDvd Q e o p t ∧
        ∃ a, rc_count Q e o a ∧ Smaller Q e o a p ∧ BVAt Q e o p x a) := by
  have pd : CountDvd Q e o p m → ¬ CountDvd Q e o p d := by
    intro pm hit
    have pv := cd_trans w hit ⟨c,hc,dc⟩
    exact hp.2.2.1 (cop p hp.1 (cd_diff w hp.1 hu pv pm vu) hit)
  obtain ⟨a,dz,_⟩ := am_total w (cd_axis w hd) z
  have ua := ag_distrib w neg dy dz (am_zero_right w (cd_axis w hd))
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro pm
    obtain ⟨j,cj⟩ := (an_group w).reversible.onto c z
    obtain ⟨k,dj,_⟩ := am_total w (cd_axis w hd) j
    have mk := bp_sum w (an_swap w vu) ua (ag_distrib w cj dc dj dz)
    obtain ⟨b,hb,pb⟩ := bp_even_neg w (bhc_signed pm) mk
    exact ⟨j,cj,d,b,k,hd,pd pm,hb,dj,pb⟩
  · intro zc
    have av := bv_mul w hp (.inl hd) (.inl hc) (bv_equal w hp am_refl) zc dz dc
    obtain ⟨k,mk,nk⟩ := bv_add w hp av (bv_equal w hp am_refl) (an_swap w ua) vu
    exact bam_gap w hp (count_add w (count_mul w hd hc dc) hu vu) (.inr mk) nk
  intro pm
  have cy : BPoClear Q e o p y := ⟨d,u,.inl hd,fun ev =>
    pd pm (bp_even_count w hp hd ev),dy,.inl hu⟩
  obtain ⟨b,l,hb,ob,bx,hl⟩ := bsim_regular w hp hA hB point cy
  obtain ⟨r,bb,_⟩ := am_total w (ad_axis w bx) b
  obtain ⟨s,bl,_⟩ := am_total w (ad_axis w bx) l
  exact ⟨fun hit => bsim_pole w hp hA hB point (poles p hp hit) cy,
    bv_reduce w hp (whole_square w hb bb)
      (fun hit => bp_odd_product w hp hb hb ob ob bb (bhc_signed hit))
      (whole_mul w hb hl bl) (am_compose w bb bx bl)⟩

#print axioms bsim_fraction
#print axioms bsim_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
