import OPCorrectionCompare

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

/-- A common exponent d·l with the extra scale l missing r.
    The correction at that exponent is u·l. -/
def OPScaledCorrection (Q : X → X → Prop) (e o r t x d u : X) : Prop :=
  rc_count Q e o d ∧ (¬ CountDvd Q e o r d) ∧ rc_count Q e o u ∧
  ∃ l k a, rc_count Q e o l ∧ (¬ CountDvd Q e o r l) ∧
    am_mul Q e o d l k ∧ am_mul Q e o u l a ∧ OPCorrection Q e o r t x k a

/-- A factor returning to one merely enlarges the extra scale. -/
theorem op_correction_skip (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (ym : am_mul Q e o y m x) (back : OPFreePeriod Q e o r t y)
    (rest : OPScaledCorrection Q e o r t m d u) :
    OPScaledCorrection Q e o r t x d u := by
  obtain ⟨hd,rd,hu,l,k,a,hl,rl,dl,ul,ma⟩ := rest
  obtain ⟨j,rj,yj⟩ := op_correction_period w hr rr back
  have hj : rc_count Q e o j := by
    obtain ⟨_,_,_,_,pow,_⟩ := yj
    exact rpow_count pow
  have hk := count_mul w hd hl dl
  obtain ⟨s,hs,lj⟩ := cd_mul w hl hj
  obtain ⟨p,_,kj⟩ := cd_mul w hk hj
  obtain ⟨b,_,aj⟩ := cd_mul w ma.1 hj
  have rs : ¬ CountDvd Q e o r s := fun hit => (count_euclid w hr hl hj lj hit).elim rl rj
  have left := op_correction_raise w hr rr yj hk (aq_comm w kj (cd_axis w hj)) am_zero_left
  have right := op_correction_raise w hr rr ma hj kj aj
  exact ⟨hd,rd,hu,s,p,b,hs,rs,op_reassociate w dl lj kj,op_reassociate w ul lj aj,
    op_correction_pair w hr rr left right ym
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩

/-- An exact block with length h and weight v changes the two
    accumulated readings to h·d and v·d+h·u. -/
theorem op_correction_add (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (ym : am_mul Q e o y m x) (hh : rc_count Q e o h) (rh : ¬ CountDvd Q e o r h)
    (block : OPCorrection Q e o r t y h v) (rest : OPScaledCorrection Q e o r t m d u)
    (hd' : am_mul Q e o h d g) (vd : am_mul Q e o v d i)
    (hu' : am_mul Q e o h u j) (ij : IntrinsicSum Q i j z) :
    OPScaledCorrection Q e o r t x g z := by
  obtain ⟨hd,rd,hu,l,k,a,hl,rl,dl,ul,ma⟩ := rest
  have hk := count_mul w hd hl dl
  have hg := count_mul w hh hd hd'
  have hz := count_add w (count_mul w block.1 hd vd) (count_mul w hh hu hu') ij
  obtain ⟨p,_,hk'⟩ := cd_mul w hh hk
  obtain ⟨b,_,vk⟩ := cd_mul w block.1 hk
  obtain ⟨c,_,ha⟩ := cd_mul w hh ma.1
  obtain ⟨n,_,zl⟩ := cd_mul w hz hl
  have rg : ¬ CountDvd Q e o r g := fun hit => (count_euclid w hr hh hd hd' hit).elim rh rd
  have bc := ad_right w (an_group w) ij (am_compose w vd dl vk) (am_compose w hu' ul ha) zl
  have left := op_correction_raise w hr rr block hk hk' vk
  have right := op_correction_raise w hr rr ma hh (aq_comm w hk' (cd_axis w hk))
    (aq_comm w ha (cd_axis w ma.1))
  exact ⟨hg,rg,hz,l,p,n,hl,rl,am_compose w hd' dl hk',zl,
    op_correction_pair w hr rr left right ym bc⟩

#print axioms OPScaledCorrection
#print axioms op_correction_skip
#print axioms op_correction_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
