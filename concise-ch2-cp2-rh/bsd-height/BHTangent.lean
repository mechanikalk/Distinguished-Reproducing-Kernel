import BHTScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {A B C M' N R U V W Y : X}

/-- The signed quotient d u multiplies t to d N. If it has the
    negative orientation, the two nonnegative products sum to zero. -/
theorem bh_tangent_clear (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hN : rc_count Q e o N) (dN : am_mul Q e o d N Y)
    (clear : BHClear Q e o n z d) (zv : IntrinsicSum Q z n v)
    (ru : ZRational Q e o u) (uu : am_mul Q e o u u v) (tu : am_mul Q e o t u N) :
    CountDvd Q e o t Y := by
  obtain ⟨b,du,hb⟩ := clear.2.2 v u zv ru uu
  obtain ⟨_,dt,_⟩ := am_total w (ad_axis w dN) t
  have tb := az_exchange w dt (aq_comm w dt (cd_axis w ht)) tu du dN
  rcases hb with pos|⟨a,ha,neg⟩
  · exact ⟨b,pos,tb⟩
  obtain ⟨_,hx,ta⟩ := cd_mul w ht ha
  have sum := ag_distrib w neg ta tb (am_zero_right w (cd_axis w ht))
  exact cd_zero w ht (ro_proper w (roc_nonnegative w hx)
    (roc_nonnegative w (count_mul w clear.1 hN dN)) sum).2

/-- Every clearing count for the tangent output root makes the
    cleared numerator divisible by 2abC, for either anchor slope sign. -/
theorem bh_tangent (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (form : BHForm Q e o q a b A B C) (num : BHNum Q e o k A B N)
    (ab : am_mul Q e o a b l) (lC : am_mul Q e o l C M') (nM : am_mul Q e o n M' t)
    (dN : am_mul Q e o d N Y) (clear : BHClear Q e o n z d)
    (src : BGSource Q e o c x U z) (pair : BGPair Q e o n c W k x U y V r s m R)
    (Br : am_mul Q e o B r A) (lm : am_mul Q e o l m h)
    (sign : SameRow Q h C ∨ IntrinsicSum Q h C o) : CountDvd Q e o t Y := by
  obtain ⟨_,zv⟩ := (an_group w).reversible.toProbeSum.total z n
  have dist := bg_distance w kc lc hi hp pn two en curve pair src zv
  obtain ⟨_,_,_,_,_,_,_,rs,rm,_⟩ := pair
  obtain ⟨ha,hb,hC,_,_,_,aa,bb,_⟩ := form
  obtain ⟨_,ru,uu,tu⟩ := bh_tangent_scale w two aa bb num ab lC nM Br rs (zr_axis w rm) lm sign dist
  obtain ⟨_,_,_,_,_,_,hN,_⟩ := num
  have ht := count_mul w (rc_succ (count_one w) two) (count_mul w (count_mul w ha hb ab) hC lC) nM
  exact bh_tangent_clear w ht hN dN clear zv ru uu tu

#print axioms bh_tangent_clear
#print axioms bh_tangent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
