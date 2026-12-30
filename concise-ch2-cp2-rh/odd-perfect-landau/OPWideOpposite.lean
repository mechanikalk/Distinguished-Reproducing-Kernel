import OPWideRemainder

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

/-- If s+t is twice an even x, any count dividing both s
    and t divides the square. The unit increment detects it. -/
theorem op_wide_opposite (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (sy : IntrinsicSum Q s y x) (xy : IntrinsicSum Q x y t)
    (hc : rc_count Q e o c) (cs : CountDvd Q e o c s) (ct : CountDvd Q e o c t)
    (cn : CountDvd Q e o c n) : SameRow Q c e := by
  obtain ⟨i,hi,di⟩ := dx
  obtain ⟨v,xv⟩ := (an_group w).reversible.toProbeSum.total x x
  have cv := cd_add w cs ct (az_rotate w sy (an_swap w xy) xv)
  have va : CountDvd Q e o v a :=
    ⟨i,hi,am_compose w (aq_comm w ((ri_double w two).mpr xv) (cd_axis w (count_mul w (rc_succ (count_one w) two) hi di))) di xx⟩
  obtain ⟨k,hk,ck⟩ := cd_diff w hc (count_one w) (cd_trans w cv va) cn ae
  exact (factor_one w hc hk ck).1

/-- The whole cofactor appears on one side. On the other side
    a common divisor would also divide the cofactor, by cancelling
    the prime from the product of two coprime divisors. -/
theorem op_wide_sides (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (pq : am_mul Q e o p q n) (hs : rc_count Q e o s)
    (sy : IntrinsicSum Q s y x) (xy : IntrinsicSum Q x y t) (qs : CountDvd Q e o q s)
    (sp : Smaller Q e o s p) (tp : Smaller Q e o t p)
    (ns : ¬ SameRow Q s o) (nt : ¬ SameRow Q t o) :
    CountGCD Q e o s n q ∧ CountCoprime Q e o t n := by
  have cover := (count_image_prime w hp.1 hp.2.1).mp hp
  have left := op_image_coprime w hp.1 cover (fun ps => read_no_back w sp (divisor_within w hp.1 ns ps))
  have right := op_image_coprime w hp.1 cover (fun pt => read_no_back w tp (divisor_within w hp.1 nt pt))
  refine ⟨op_cofactor_gcd w hs hq nq qs hp.1 (aq_comm w pq (cd_axis w hq)) left,?_⟩
  intro c hc ct cn
  obtain ⟨u,_,pc⟩ := cd_mul w hp.1 hc
  have cop : CountCoprime Q e o p c := fun j hj jp jc => right j hj (cd_trans w jc ct) jp
  have un := crt_product_dvd w hp.1 hc pc cop ⟨q,hq,pq⟩ cn
  have cs := cd_trans w (op_unscale w hp.2.1 hc pc pq un) qs
  exact op_wide_opposite w two dx xx ae sy xy hc cs ct cn

#print axioms op_wide_opposite
#print axioms op_wide_sides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
