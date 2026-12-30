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
variable {e o f b h k n r s t : X}

/-- The excess of the squared sum over four copies of k. -/
def BZDelta (Q : X → X → Prop) (e o k s h : X) : Prop :=
  ∃ z u l, am_mul Q e o s s z ∧ IntrinsicSum Q k k u ∧
    IntrinsicSum Q u u l ∧ IntrinsicSum Q l h z

/-- The sum and the difference give the two doubles. The square
    gap therefore measures four copies of the product. -/
theorem bz_delta (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (ar : Aligned Q e r) (at' : Aligned Q e t)
    (rt : IntrinsicSum Q r t s) (td : IntrinsicSum Q t b r)
    (bb : am_mul Q e o b b h) : BZDelta Q e o k s h ↔ am_mul Q e o r t k := by
  have grp := an_group w
  have total := grp.reversible.toProbeSum.total
  obtain ⟨A,rr⟩ := total r r
  obtain ⟨B,tt⟩ := total t t
  have bs := az_rotate w (an_swap w td) (an_swap w rt) rr
  have bB := az_rotate w (an_swap w td) tt rt
  obtain ⟨z,ss,_⟩ := am_total w (an_sum_axis w ar at' rt) s
  obtain ⟨v,prod,_⟩ := am_total w ar t
  obtain ⟨u,vv⟩ := total v v
  obtain ⟨l,uu⟩ := total u u
  obtain ⟨j,nn,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) n
  have jv := am_compose w nn ((ri_double w two).mpr vv) ((ri_double w two).mpr uu)
  have BA := aq_quad w nn (aq_comm w prod at') ((ri_double w two).mpr tt)
    ((ri_double w two).mpr rr) jv
  have hl := bp_square_gap w bb ss bs bB BA
  constructor
  · rintro ⟨Z,U,L,sq,kk,UU,Lh⟩
    have lL := grp.cancel hl (an_swap w Lh) (am_congr w ss sq am_refl am_refl)
    have vk := ri_half_unique w vv kk (ri_half_unique w uu UU lL)
    exact am_move w prod am_refl am_refl vk
  intro mul
  have vk := am_congr w prod mul am_refl am_refl
  exact ⟨z,u,l,ss,(ag_rows w vk vk am_refl).mp vv,uu,an_swap w hl⟩

/-- Halve the sum of the two prescribed readings, then use the
    remaining summand to recover the other rational row. -/
theorem bz_halves (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (hs : ZRational Q e o s) (hb : ZRational Q e o b) :
    ∃ r t, ZRational Q e o r ∧ ZRational Q e o t ∧
      IntrinsicSum Q r t s ∧ IntrinsicSum Q t b r := by
  have grp := an_group w
  have hn := zr_whole w (.inl (rc_succ (count_one w) two))
  obtain ⟨a,sb⟩ := grp.reversible.toProbeSum.total s b
  obtain ⟨r,nr⟩ := by_div w (zr_axis w hn) (ri_two_live w two) a
  have hr := bp_div w hn (zr_add w hs hb sb) (ri_two_live w two) nr
  obtain ⟨t,rt⟩ := grp.reversible.onto r s
  exact ⟨r,t,hr,zr_sub w hs hr rt,rt,
    an_swap w (az_difference w sb ((ri_double w two).mp nr) rt)⟩

#print axioms BZDelta
#print axioms bz_delta
#print axioms bz_halves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
