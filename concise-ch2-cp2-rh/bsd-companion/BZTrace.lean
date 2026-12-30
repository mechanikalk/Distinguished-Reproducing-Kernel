import BYReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j k l n p q r s t v x T : X}
variable {K L : X → X → X → Prop}

/-- When the two distances multiply to the anchor trace, their sum
    determines the trace quotient and the quotient determines the sum. -/
theorem bz_trace (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (qj : am_mul Q e o q j k) (qq : IntrinsicSum Q q q l)
    (rx : ZRational Q e o x) (xr : IntrinsicSum Q x n r) (nr : ¬ SameRow Q r o)
    (av : Aligned Q e v) (rv : am_mul Q e o r v T) (rt : am_mul Q e o r t k)
    (sum : IntrinsicSum Q r t s) :
    BPTrace Q e o K L i p x T ↔ IntrinsicSum Q v l s := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have total := grp.reversible.toProbeSum.total
  obtain ⟨a,qa⟩ := grp.reversible.onto q o
  obtain ⟨b,eb⟩ := grp.reversible.onto e x
  have qb := defect_assoc w (an_swap w en) eb (an_swap w xr)
  obtain ⟨h,ab⟩ := total a b
  have lh := bp_grid w qa qb (zero r).1 qq ab
  obtain ⟨d,hd⟩ := grp.reversible.onto h v
  obtain ⟨z,bb,_⟩ := am_total w (az_diff_axis w am_unit (zr_axis w rx) eb) b
  obtain ⟨C,qC⟩ := total q z
  obtain ⟨B,TB⟩ := grp.reversible.onto T C
  have left := bp_anchor_column w two en nn qj qa av
  have right : BPColumn Q e o q v o b r B :=
    ⟨z,C,T,T,qb,bb,qC,aq_comm w rv av,(zero T).2,TB⟩
  have ar := ad_axis w rv
  have root := bp_root w left right ab hd ar am_zero_left
  constructor
  · rintro ⟨c,ec,read⟩
    have bc := grp.cancel eb ec am_refl
    have qT := (hj_trace w kc lc hi hp pn (am_move w bb bc bc am_refl) en).mp read
    have Bo := grp.cancel TB (zero T).2 (grp.single qC qT)
    have ne : ¬ SameRow Q a b := fun eq =>
      nr (grp.single qb ((ag_rows w am_refl eq am_refl).mp qa))
    have rd := (root.mp (am_move w (am_zero_right w ar) am_refl (am_rev Bo) am_refl)).resolve_left ne
    have dt := (am_cancel w nr rd rt).mpr am_refl
    exact an_swap w (az_rotate w lh ((ag_rows w am_refl dt am_refl).mp hd) sum)
  intro vl
  have ht := an_swap w (az_difference w sum (an_swap w vl) lh)
  have td := grp.cancel ht hd am_refl
  have rB := root.mpr (.inr (am_move w rt am_refl td am_refl))
  have Bo := ((am_zero w rB).mp am_refl).resolve_left nr
  have TC := (rc_add_zero w Bo).mp TB
  exact ⟨b,eb,(hj_trace w kc lc hi hp pn bb en).mpr
    ((ag_rows w am_refl am_refl (am_rev TC)).mp qC)⟩

#print axioms bz_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
