import OPPrimeBelow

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

/-- At an even x, a common divisor g of the return and both
    gap products p(p−x), p(p+x) divides p. Their difference
    gives 2px, and the original return removes x. -/
theorem op_gap_common (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hp : rc_count Q e o p) (xh : IntrinsicSum Q x h p) (xp : IntrinsicSum Q x p k)
    (ph : am_mul Q e o p h b) (pk : am_mul Q e o p k c)
    (hg : rc_count Q e o g) (gn : CountDvd Q e o g n)
    (gb : CountDvd Q e o g b) (gc : CountDvd Q e o g c) : CountDvd Q e o g p := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      (law.reversible.toProbeSum.zero (ra_origin w) e).1 de),fun _ _ hi hj => factor_two w hi hj two⟩
  have odd : ¬ CountDvd Q e o d g := by
    intro dg
    obtain ⟨r,hr,dr⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
      (cd_trans w dg gn) ae
    exact pd.2.2.1 (factor_one w hd hr dr).1
  obtain ⟨u,xu⟩ := law.reversible.toProbeSum.total x x
  have hu := az_rotate w (an_swap w xh) xu (an_swap w xp)
  obtain ⟨t,ht,px⟩ := cd_mul w hp hx
  obtain ⟨l,hl,pu⟩ := cd_mul w hp (count_add w hx hx xu)
  have gl := cd_diff w hg hl gb gc (ag_distrib w hu ph pu pk)
  have gt := op_peel w pd ht ((ri_double w two).mpr (ag_distrib w xu px px pu)) hg odd gl
  have ha := count_mul w hx hx xx
  obtain ⟨s,_,pa⟩ := cd_mul w hp ha
  obtain ⟨v,_,pn⟩ := cd_mul w hp (rc_succ ha ae)
  have gs := cd_trans w gt (show CountDvd Q e o t s from ⟨x,hx,am_compose w px xx pa⟩)
  have gv := cd_trans w gn ⟨p,hp,aq_comm w pn (cd_axis w (rc_succ ha ae))⟩
  exact cd_diff w hg hp gs gv (ag_distrib w ae pa (am_one_right w (cd_axis w hp)) pn)

/-- The same motion must contain the three returns at x,
    the reflection of x in p, and the translate by p+p. -/
def OPSharedImage (Q : X → X → Prop) (e o i x p g : X) : Prop :=
  ∃ A B h y k z n s t, pmv_pair Q A B ∧ A e g ∧ rc_count Q e o h ∧
    IntrinsicSum Q x h p ∧ IntrinsicSum Q p h y ∧
    IntrinsicSum Q x p k ∧ IntrinsicSum Q k p z ∧
    OPColumnReturn Q e i x n ∧ OPColumnReturn Q e i y s ∧ OPColumnReturn Q e i z t ∧
    RowMoved Q (rc_count Q e o) A n ∧ RowMoved Q (rc_count Q e o) A s ∧
    RowMoved Q (rc_count Q e o) A t

#print axioms op_gap_common
#print axioms OPSharedImage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
