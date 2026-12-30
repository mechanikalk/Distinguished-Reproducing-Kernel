import BSDJunction
import BSDPositive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}


variable {h g : X}

/-- The constant is already supplied by the negative common label.
    Two readings of 3² identify that same cube as the excess over 1. -/
theorem bsd_eight (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e q) (cube : hs_cube Q e o n c)
    (qq : am_mul Q e o q q m) : IntrinsicSum Q c e m := by
  obtain ⟨d,nn,nd⟩ := cube
  have rn := ad_axis w nn
  have rq := ad_axis w qq
  obtain ⟨s,nq,_⟩ := am_total w rn q
  have ds := ag_distrib w three nn (am_one_right w rn) nq
  have sm := ag_distrib w three (aq_comm w nq rq) (am_one_right w rq) qq
  have sc := defect_assoc w ds ((ri_double w two).mp nn) ((ri_double w two).mp nd)
  exact defect_assoc w sc three sm

/-- With u=1+a and r=u+2 the product of r and the measured trace
    is u³+2³. No curve equation is used to obtain this product. -/
theorem bsd_factor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e q)
    (cube : hs_cube Q e o n c) (eu : IntrinsicSum Q e a u)
    (un : IntrinsicSum Q u n r) (uk : hs_cube Q e o u k)
    (aa : am_mul Q e o a a z) (qt : IntrinsicSum Q q z t)
    (rt : am_mul Q e o r t b) : IntrinsicSum Q k c b := by
  have rq := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨j,qq,_⟩ := am_total w rq q
  obtain ⟨m,qz,_⟩ := am_total w rq z
  obtain ⟨s,qs,_⟩ := am_total w rq t
  obtain ⟨y,ey⟩ := (an_group w).reversible.toProbeSum.total e m
  obtain ⟨d,ad,_⟩ := am_total w (ad_axis w aa) t
  obtain ⟨v,uu,uv⟩ := id uk
  have yd := fibre_expand w two three aa qt qz ey ad ⟨u,v,eu,uu,uv⟩
  have cy := az_rotate w (bsd_eight w two three cube qq) ey (ag_distrib w qt qq qz qs)
  have qa := defect_assoc w three eu (an_swap w un)
  have sd := ad_right w (an_group w) qa qs ad rt
  exact an_swap w (az_rotate w cy yd sd)

/-- Every affine ordinate is tested, before imposing any rationality.
    This equivalence includes r=0 and trace=0 without cancellation. -/
theorem bsd_pullback (w : rw_marked Q e o f M D P)
    (uk : hs_cube Q e o u k) (add : IntrinsicSum Q k c b) :
    FibrePoint Q e o c u v ↔ am_mul Q e o v v b := by
  constructor
  · rintro ⟨_,_,⟨_,uu,up⟩,vv,sum⟩
    obtain ⟨_,sq,mul⟩ := uk
    have pk := am_congr w up mul am_refl (am_congr w uu sq am_refl am_refl)
    exact am_move w vv am_refl am_refl ((an_group w).single
      ((ag_rows w pk am_refl am_refl).mp sum) add)
  exact fun vv => ⟨k,b,uk,vv,add⟩

/-- On the smooth member the two mechanisms for a zero ordinate
    are disjoint and are separated by membership in the unit field. -/
def BSDCubic (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i p n c : X) : Prop :=
  ¬ FibreSingular Q e o c ∧
  ∀ x y a u r, ap_value Q e o x y a → IntrinsicSum Q e a u → IntrinsicSum Q u n r →
    ∃ k t b, K x y k ∧ ProbeTrace Q e o K L i a p t ∧ am_mul Q e o r t b ∧
      IntrinsicSum Q k c b ∧ (∀ v, FibrePoint Q e o c u v ↔ am_mul Q e o v v b) ∧
      (FibrePoint Q e o c u o ↔ SameRow Q r o ∨ BSDHidden Q K L x y) ∧
      (FibrePoint Q e o c u o → (UnitField Q e o u ↔ SameRow Q r o)) ∧
      (BSDHidden Q K L x y → ¬ UnitField Q e o u)

theorem bsd_cubic (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (pn : NormAt Q e o p n) (two : IntrinsicSum Q e e n) (cube : hs_cube Q e o n c) :
    BSDCubic Q e o K L i p n c := by
  refine ⟨fun bad => ri_two_live w two ((hs_cube_zero w cube).mp
    ((fibre_singular w).mp bad)),?_⟩
  intro x y a u r xy eu un
  obtain ⟨q,nq⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨z,aa,_⟩ := am_total w xy.1 a
  obtain ⟨t,qt⟩ := (an_group w).reversible.toProbeSum.total q z
  have rn := an_sum_axis w am_unit am_unit two
  have ru := an_sum_axis w am_unit xy.1 eu
  obtain ⟨k,uk,_⟩ := denominator_cube w ru
  obtain ⟨b,rt,_⟩ := am_total w (an_sum_axis w ru rn un) t
  have add := bsd_factor w two nq cube eu un uk aa qt rt
  have trace := (hj_trace w kc lc hi hp pn aa (an_swap w nq)).mpr qt
  have hidden := bsd_hidden w kc lc xy aa two nq
  have to' : SameRow Q t o ↔ BSDHidden Q K L x y :=
    ⟨fun to' => hidden.mpr ((ag_rows w am_refl am_refl to').mp qt),
      fun hit => (an_group w).single qt (hidden.mp hit)⟩
  have eq : FibrePoint Q e o c u o ↔ SameRow Q r o ∨ BSDHidden Q K L x y := by
    refine (bsd_pullback w uk add).trans ⟨?_,?_⟩
    · intro oo
      exact ((am_zero w rt).mp ((am_zero w oo).mpr (.inl am_refl))).imp (fun a => a) to'.mp
    intro cases'
    have bo := (am_zero w rt).mpr (cases'.imp (fun a => a) to'.mpr)
    exact am_move w am_zero_left am_refl am_refl (am_rev bo)
  have one := zr_whole w (.inl (count_one w))
  have neg : BSDHidden Q K L x y → ¬ UnitField Q e o u := by
    intro hit rat
    have ra := zr_sub w ((field_rational w).mp rat) one eu
    exact (bsd_rational w kc lc hi ra trace).2 (to'.mpr hit)
  obtain ⟨v,uu,uv⟩ := id uk
  refine ⟨k,t,b,(kc _ _ _).mpr ⟨a,xy,u,v,eu,uu,uv⟩,trace,rt,add,
    fun _ => bsd_pullback w uk add,eq,?_,neg⟩
  intro point
  refine ⟨fun rat => (eq.mp point).resolve_right (fun h => neg h rat),?_⟩
  intro ro
  exact (field_rational w).mpr (zr_neg w (zr_add w one one two)
    (an_swap w ((ag_rows w am_refl am_refl ro).mp un)))

#print axioms bsd_eight
#print axioms bsd_factor
#print axioms bsd_pullback
#print axioms BSDCubic
#print axioms bsd_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
