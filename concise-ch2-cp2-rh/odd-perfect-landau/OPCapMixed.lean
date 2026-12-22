import OPCapDistinct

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


/-- The same full power of q gives all three bounds. The two
    adjacent multiples of x constrain both pieces of p^x. When
    q exceeds the multiplier, folding at q^j constrains q itself. -/
theorem op_cap_mixed {A B L Y W X' G C T H H' P' J S : X}
    (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k A)
    (ke : IntrinsicSum Q k e L) (first : DivisorRead Q e o A i B)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y)
    (nj : ¬ SameRow Q j o) (scan : DivisorRead Q e o Y l W)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (ge : ¬ SameRow Q g e)
    (gv : CountDvd Q e o g v) (px : rpow_at Q e o p x X')
    (gx : am_mul Q e o g X' W) (gh : am_mul Q e o g h G)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) (pv : ¬ CountDvd Q e o p v)
    (vb : am_mul Q e o v B b) (div : CountDvd Q e o Y b)
    (nu : ¬ SameRow Q u o) (ux : am_mul Q e o u x n)
    (lc : IntrinsicSum Q n c L) (cr : IntrinsicSum Q c r x) (nr : ¬ SameRow Q r o)
    (pc : rpow_at Q e o p c C) (pr : rpow_at Q e o p r T) (gu : rpow_at Q e o G u H)
    (hg' : am_mul Q e o H G H') (gp : rpow_at Q e o g u P')
    (du : rpow_at Q e o d u J) (pj : am_mul Q e o P' J S) :
    (Within Q e o q v ∨ ∃ s, IntrinsicSum Q S S s ∧ Within Q e o q s) ∧
    (∃ i j, IntrinsicSum Q H e i ∧ am_mul Q e o v i j ∧ Within Q e o T j) ∧
    (∃ i j, IntrinsicSum Q H' e i ∧ am_mul Q e o v i j ∧ Within Q e o C j) := by
  have hC := op_period_power_count w hp.1 pc
  have hT := op_period_power_count w hp.1 pr
  have hG := count_mul w hg hh gh
  have hH := op_period_power_count w hG gu
  have nh : ¬ SameRow Q h o := fun ho =>
    hq.2.2.1 (am_rev ((rc_add_zero w ho).mp (an_swap w he)))
  have nG := aq_live w gh ng nh
  have hH' := count_mul w hH hG hg'
  have nH' := aq_live w hg' (op_pow_live w nG gu) nG
  obtain ⟨t,ht,hd⟩ := cd_mul w hH' hT
  have ct := (rpow_add_iff w pc pr cr).mp px
  have xy := op_cap_base w two hq full scan hg ge
    (op_period_power_count w hp.1 px) (op_pow_live w hp.2.1 px) gx
  obtain ⟨miss,ce,ne⟩ := op_cap_distinct w hp pc pv hg ge gv hh gh nu gp gu hg'
  constructor
  · rcases op_cap_strip w hv nv (count_read_counts w first.2).2.2 hq full vb div with small|yb
    · exact .inl small
    have lock := (op_cap_return_one w hp pow ke first hq full scan hh he hg px gx gh
      yb ux lc cr pc pr gu hg' hd).1
    obtain ⟨a,ha,aj⟩ := (rc_cases (rpow_count full)).resolve_left nj
    obtain ⟨R,_,qa,_⟩ := rpow_total w (cd_axis w hq.1) ha
    obtain ⟨y,cc⟩ := (an_group w).reversible.toProbeSum.total C C
    obtain ⟨s,ss⟩ := (an_group w).reversible.toProbeSum.total S S
    exact .inr ⟨s,ss,op_cap_prime w two hq hh he qa ((rpow_step w qa aj).mp full)
      hg gh gp du gu pj hC cc (op_cap_half w hp pc pr nr ct xy cc) miss lock ss⟩
  obtain ⟨a,_,vc⟩ := cd_mul w hv hC
  obtain ⟨b',_,vh⟩ := cd_mul w hv hH
  obtain ⟨s,_,vt⟩ := cd_mul w hv ht
  have signs := op_cap_return w hp pow ke first hq full scan hh he hg px gx gh
    hv vb div ux lc cr pc pr gu hg' hd vc vh vt
  exact op_cap_adjacent w hv nv (count_read_counts w scan.2).1 hC (op_pow_live w hp.2.1 pc)
    hT (op_pow_live w hp.2.1 pr) hH hH' nH' ne ce ct xy hd vc vh vt signs

#print axioms op_cap_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
