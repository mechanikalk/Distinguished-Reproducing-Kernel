import AbcEstimateProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c k l m r s t x : X}

/-- The next radical divides m(sr), with s at most c. Descending
    from c² leaves the base mr, so the multiplier for t at index k
    is H times m raised to k+1. -/
theorem abc_fresh_descent (w : rw_marked Q e o f M D P) {C R S J L H T : X}
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hR : rc_count Q e o R)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ht : rc_count Q e o t)
    (sc : Within Q e o s c) (tc : Within Q e o t c)
    (cc : am_mul Q e o c c C) (sr : am_mul Q e o s r S)
    (div : ∀ y, am_mul Q e o m S y → CountDvd Q e o R y)
    (kl : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l L) (jk : IntrinsicSum Q J e L)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (ml : rpow_at Q e o m l x) (HT : am_mul Q e o H x T)
    (estimate : AbcEstimate Q e o C R J H) : AbcEstimate Q e o t r k T := by
  obtain ⟨v,hv,mr⟩ := cd_mul w hm hr
  have nv := aq_live w mr nm nr
  obtain ⟨y,_,mS⟩ := cd_mul w hm (count_mul w hs hr sr)
  have vs := am_compose w mr (aq_comm w sr (cd_axis w hr)) mS
  obtain ⟨b,_,vc⟩ := cd_mul w hv hc
  have Ry := divisor_within w hR (aq_live w vs nv ns) (div y mS)
  have Rb := within_trans w Ry (abc_mul_mono w hv hc (abc_within_self w v) sc vs vc)
  obtain ⟨j,lj⟩ := (an_group w).reversible.toProbeSum.total l k
  have jJ := rc_injective w ((rc_add_step w kl lj).mp ll) jk am_refl
  have lk := (ag_rows w am_refl am_refl jJ).mp lj
  have lower := abc_square_descent w hc nc hv nv hH nH hR cc vc Rb kl lk estimate
  exact abc_estimate_lower w ht hc tc (abc_estimate_scale w hm hr hH kl mr ml HT lower)

#print axioms abc_fresh_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
