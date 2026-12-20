import AbcSmoothStripBound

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

/-- Fix a row s that contains all the prime divisors of the three
    terms. Only heights on the side c^k ≤ s^(k+1) are counted.
    Each positive j with j s^k < c^k gives a separate entry. -/
def AbcSmoothEntry (Q : X → X → Prop) (e o s k l a b j : X) : Prop :=
  AbcSmooth Q e o s a ∧ AbcSmooth Q e o s b ∧ CountCoprime Q e o a b ∧
  rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
  ∃ c x y z t, IntrinsicSum Q a b c ∧ AbcSmooth Q e o s c ∧
    rpow_at Q e o c k x ∧ rpow_at Q e o s k y ∧ rpow_at Q e o s l z ∧
    am_mul Q e o j y t ∧ Smaller Q e o t x ∧ Within Q e o x z

theorem abc_smooth_support (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hs : rc_count Q e o s) :
    CountDvd Q e o r s ↔ AbcSmooth Q e o s a ∧ AbcSmooth Q e o s b ∧ AbcSmooth Q e o s c := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,na,nb,_,_,⟨t,ab,tc⟩,rad⟩ := point
  have ht := count_mul w ha hb ab
  constructor
  · intro rs
    have read {x : X} (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
        (xn : CountDvd Q e o x n) : AbcSmooth Q e o s x :=
      ⟨hx,nx,fun p hp px => (rad.2 s hs).mp rs p hp.1 hp.2.1
        ((count_image_prime w hp.1 hp.2.1).mp hp) (cd_trans w px xn)⟩
    have tn : CountDvd Q e o t n := ⟨c,hc,tc⟩
    exact ⟨read ha na (cd_trans w ⟨b,hb,ab⟩ tn),
      read hb nb (cd_trans w ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩ tn),
      read hc nc ⟨t,ht,aq_comm w tc (cd_axis w hc)⟩⟩
  rintro ⟨sa,sb,sc⟩
  refine (rad.2 s hs).mpr ?_
  intro p hp np image pn
  have prime := (count_image_prime w hp np).mpr image
  rcases count_euclid w prime ht hc tc pn with pt|pc
  · exact (count_euclid w prime ha hb ab pt).elim (sa.2.2 p prime) (sb.2.2 p prime)
  exact sc.2.2 p prime pc

theorem abc_smooth_point (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (sa : AbcSmooth Q e o s a) (sb : AbcSmooth Q e o s b)
    (cop : CountCoprime Q e o a b) (sum : IntrinsicSum Q a b c) (sc : AbcSmooth Q e o s c) :
    ∃ n r, AbcPoint Q e o a b c n r ∧ CountDvd Q e o r s := by
  obtain ⟨t,ht,ab⟩ := cd_mul w sa.1 sb.1
  obtain ⟨n,hn,tc⟩ := cd_mul w ht sc.1
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w tc (aq_live w ab sa.2.1 sb.2.1) sc.2.1)
  have point : AbcPoint Q e o a b c n r :=
    ⟨sa.1,sb.1,sa.2.1,sb.2.1,cop,sum,⟨t,ab,tc⟩,rad⟩
  exact ⟨n,r,point,(abc_smooth_support w point hs).mpr ⟨sa,sb,sc⟩⟩

theorem abc_smooth_entry (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (kl : IntrinsicSum Q k e l)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s v)
    (hit : AbcSmoothEntry Q e o s k l a b j) :
    (AbcSmooth Q e o s a ∧ Within Q e o a v) ∧
    (AbcSmooth Q e o s b ∧ Within Q e o b v) ∧
    rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Smaller Q e o j s := by
  obtain ⟨sa,sb,_,hj,nj,c,x,y,z,t,sum,sc,ck,sk,sl,jy,tx,xz⟩ := hit
  obtain ⟨js,cv⟩ := abc_smooth_strip_bound w hk nk kl hs ns sc.1 sc.2.1 hj ck sk sl jy tx xz ss
  exact ⟨⟨sa,within_trans w ⟨b,sb.1,sum⟩ cv⟩,
    ⟨sb,within_trans w ⟨a,sa.1,an_swap w sum⟩ cv⟩,hj,nj,js⟩

#print axioms AbcSmoothEntry
#print axioms abc_smooth_support
#print axioms abc_smooth_point
#print axioms abc_smooth_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
