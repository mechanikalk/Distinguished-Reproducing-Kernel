import CountDivisibility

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

/-- The gcd also works after simultaneous scaling. This lets us apply
    the Euclidean algorithm to the product test without assuming it. -/
def CountGCD (Q : X → X → Prop) (e o a b d : X) : Prop :=
  rc_count Q e o d ∧ CountDvd Q e o d a ∧ CountDvd Q e o d b ∧
  ∀ c k x y z, rc_count Q e o c → rc_count Q e o k →
    am_mul Q e o k a x → am_mul Q e o k b y → am_mul Q e o k d z →
      CountDvd Q e o c x → CountDvd Q e o c y → CountDvd Q e o c z

theorem count_gcd (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) : ∃ d, CountGCD Q e o a b d := by
  refine row_count_descent w
    (fun n => ∀ m, rc_count Q e o m → ∃ d, CountGCD Q e o m n d) ?_ hb a ha
  intro n hn ih m hm
  rcases hs_row_cases w n o with no|nn
  · refine ⟨m,hm,cd_self w hm,cd_zero w hm no,?_⟩
    intro c k x y z _ _ kx _ kz cx _
    exact cd_move w cx am_refl (am_congr w kx kz am_refl am_refl)
  obtain ⟨q,p,r,t,hq,nq,pr,hr,ht,rt,nt⟩ := count_remainder w hm hn nn
  obtain ⟨d,hd,dn,dr,gen⟩ := ih r hr ⟨t,ht,nt,rt⟩ n hn
  refine ⟨d,hd,cd_add w (cd_trans w dn ⟨q,hq,nq⟩) dr pr,dn,?_⟩
  intro c k x y z hc hk km kn kd cx cy
  obtain ⟨u,_,kp⟩ := cd_mul w hk (count_mul w hn hq nq)
  obtain ⟨v,hv,kr⟩ := cd_mul w hk hr
  have cu := cd_trans w cy ⟨q,hq,am_compose w kn nq kp⟩
  exact gen c k y v z hc hk kn kr kd cy (cd_diff w hc hv cu cx (ag_distrib w pr kp kr km))

theorem count_greatest (w : rw_marked Q e o f M D P) (gcd : CountGCD Q e o a b d)
    (hc : rc_count Q e o c) (ca : CountDvd Q e o c a) (cb : CountDvd Q e o c b) :
    CountDvd Q e o c d :=
  gcd.2.2.2 c e a b d hc (count_one w) am_one_left am_one_left am_one_left ca cb

theorem count_gcd_unique (w : rw_marked Q e o f M D P)
    (gd : CountGCD Q e o a b d) (gc : CountGCD Q e o a b c) : SameRow Q d c :=
  cd_antisymm w (count_greatest w gc gd.1 gd.2.1 gd.2.2.1)
    (count_greatest w gd gc.1 gc.2.1 gc.2.2.1)

theorem count_euclid (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : am_mul Q e o x y z) (div : CountDvd Q e o p z) :
    CountDvd Q e o p x ∨ CountDvd Q e o p y := by
  obtain ⟨d,hd,⟨k,hk,dk⟩,dx,gen⟩ := count_gcd w hp.1 hx
  rcases hp.2.2.2 d k hd hk dk with de|ke
  · obtain ⟨t,_,py⟩ := cd_mul w hp.1 hy
    exact .inr (gen p y t z y hp.1 hy (aq_comm w py (cd_axis w hy))
      (aq_comm w xy (cd_axis w hy))
      (am_move w (am_one_right w (cd_axis w hy)) am_refl (am_rev de) am_refl)
      ⟨y,hy,py⟩ div)
  exact .inl (cd_move w dx (am_congr w (am_one_right w (cd_axis w hd)) dk am_refl (am_rev ke)) am_refl)

/-- Primality is the prime-divisor property among the counts
    other than zero and the unit. -/
theorem count_product_iff (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (ne : ¬ SameRow Q p e) :
    CountPrime Q e o p ↔ ∀ x y z, rc_count Q e o x → rc_count Q e o y →
      am_mul Q e o x y z → CountDvd Q e o p z →
        CountDvd Q e o p x ∨ CountDvd Q e o p y := by
  refine ⟨fun prime _ _ _ => count_euclid w prime,fun test => ⟨hp,np,ne,?_⟩⟩
  intro x y hx hy xy
  rcases test x y p hx hy xy (cd_self w hp) with px|py
  · have xp := cd_antisymm w ⟨y,hy,xy⟩ px
    exact .inr ((am_cancel w np (am_move w xy xp am_refl am_refl)
      (am_one_right w (cd_axis w hp))).mpr am_refl)
  have yp := cd_antisymm w ⟨x,hx,aq_comm w xy (cd_axis w hy)⟩ py
  exact .inl ((am_cancel w np (am_move w (aq_comm w xy (cd_axis w hy)) yp am_refl am_refl)
    (am_one_right w (cd_axis w hp))).mpr am_refl)

#print axioms CountGCD
#print axioms count_gcd
#print axioms count_greatest
#print axioms count_gcd_unique
#print axioms count_euclid
#print axioms count_product_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
