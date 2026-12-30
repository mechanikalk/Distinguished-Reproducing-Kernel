import AbcTail
import AbcSupport
import AbcGrowth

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

/-- Every prime image of u*v*c contains (d*t)*v whenever the images
    of u contain d and those of c contain t. -/
theorem abc_growth_radical (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (ht : rc_count Q e o t)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (hc : rc_count Q e o c)
    (dt : am_mul Q e o d t s) (sv : am_mul Q e o s v x)
    (uv : am_mul Q e o u v b) (bc : am_mul Q e o b c n)
    (high : ∀ p, CountPrime Q e o p → CountDvd Q e o p u → CountDvd Q e o p d)
    (low : ∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t)
    (rad : AbcRadical Q e o n r) : CountDvd Q e o r x := by
  have hs := count_mul w hd ht dt
  have sx : CountDvd Q e o s x := ⟨v,hv,sv⟩
  refine (rad.2 x (count_mul w hs hv sv)).mpr ?_
  intro p hp np cover pn
  have prime := (count_image_prime w hp np).mpr cover
  rcases (abc_support_product w hu hv hc uv bc prime).mp pn with pu|pv|pc
  · exact cd_trans w (cd_trans w (high p prime pu) ⟨t,ht,dt⟩) sx
  · exact cd_trans w pv ⟨s,hs,aq_comm w sv (cd_axis w hv)⟩
  exact cd_trans w (cd_trans w (low p prime pc) ⟨d,hd,aq_comm w dt (cd_axis w ht)⟩) sx

/-- For every multiplier the linear bound fails even when every prime
    divisor of the sum divides three. -/
theorem abc_linear_support (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ d t b c n r z, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧
      AbcPoint Q e o e b c n r ∧ am_mul Q e o k r z ∧ Smaller Q e o z c ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p c → CountDvd Q e o p t) := by
  obtain ⟨d,t,_,two,three,_,hd,ht,_⟩ := abc_support_example w
  obtain ⟨s,hs,dt⟩ := cd_mul w hd.1 ht.1
  obtain ⟨j,hj,ks⟩ := cd_mul w hk hs
  obtain ⟨b,c,u,v,hb,nb,sum,hu,hv,uv,ju,high,low⟩ := abc_growth w two three hj
  have hc := count_add w (count_one w) hb sum
  have nc := fun co => nb (ro_proper w (roc_nonnegative w (count_one w)) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp sum)).2
  have cop : CountCoprime Q e o e b := by
    rintro p hp ⟨y,hy,py⟩ _
    exact (factor_one w hp hy py).1
  obtain ⟨n,hn,bc⟩ := cd_mul w hb hc
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w bc nb nc)
  have point : AbcPoint Q e o e b c n r :=
    ⟨count_one w,hb,am_one_live w,nb,cop,sum,⟨b,am_one_left,bc⟩,rad⟩
  obtain ⟨x,hx,sv⟩ := cd_mul w hs hv
  obtain ⟨y,_,kx⟩ := cd_mul w hk hx
  obtain ⟨z,_,kr⟩ := cd_mul w hk rad.1
  have div := abc_growth_radical w hd.1 ht.1 hu hv hc dt sv uv bc high low rad
  have nv : ¬ SameRow Q v o := fun vo => nb ((am_zero w uv).mpr (.inr vo))
  have rx := divisor_within w rad.1 (aq_live w sv (aq_live w dt hd.2.1 ht.2.1) nv) div
  have zy := abc_mul_mono w hk hx (abc_within_self w k) rx kr kx
  obtain ⟨g,hg,zg⟩ := within_trans w zy
    (abc_mul_mono w hj hv ju (abc_within_self w v) (am_compose w ks sv kx) uv)
  obtain ⟨h,gh⟩ := (an_group w).reversible.toProbeSum.total g e
  exact ⟨d,t,b,c,n,r,z,two,three,point,kr,
    ⟨h,rc_succ hg gh,roc_live w hg gh,az_rotate w zg gh (an_swap w sum)⟩,low⟩

/-- No count multiplier works at exponent one. -/
theorem abc_linear_fails (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ b c n r z, AbcPoint Q e o e b c n r ∧
      am_mul Q e o k r z ∧ Smaller Q e o z c := by
  obtain ⟨_,_,b,c,n,r,z,_,_,point,kr,zc,_⟩ := abc_linear_support w hk
  exact ⟨b,c,n,r,z,point,kr,zc⟩

#print axioms abc_growth_radical
#print axioms abc_linear_support
#print axioms abc_linear_fails
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
