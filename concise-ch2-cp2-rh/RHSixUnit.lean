import RHCentral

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The two roots of X²-X+1. There is no primitive root parameter in
    the datum. The witness below uses the recovered square root of -3. -/
def SixthPair (Q : X → X → Prop) (e o u v : X) :=
  Aligned Q e v ∧ IntrinsicSum Q u v e ∧ am_mul Q e o u v e

theorem sixth_pair (w : rw_marked Q e o f M D P) :
    ∃ u v, SixthPair Q e o u v := by
  have g := an_group w
  obtain ⟨d,rd,dd,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨k,rk,dk,_⟩ := ah_sum w rd rd
  obtain ⟨m,km⟩ := g.reversible.onto k e
  obtain ⟨t,rt,sq⟩ := rr_root w (az_diff_axis w rk am_unit km)
  obtain ⟨a,ra,et,_⟩ := ah_sum w am_unit rt
  obtain ⟨b,bt⟩ := g.reversible.onto t e
  have rb := az_diff_axis w rt am_unit bt
  have ab := defect_assoc w et bt dd
  obtain ⟨j,tj,_⟩ := am_total w ra t
  have tj' := ad_right w g et am_one_left sq tj
  obtain ⟨l,al,_⟩ := am_total w ra b
  have ja := ag_distrib w bt tj al (am_one_right w ra)
  have kj := az_rotate w km (an_swap w tj') et
  have prod := am_move w al am_refl am_refl (g.cancel ja (an_swap w kj) am_refl)
  obtain ⟨u,du⟩ := ap_divide w rd ra (ri_two_live w dd)
  obtain ⟨v,dv⟩ := ap_divide w rd rb (ri_two_live w dd)
  have ru := ad_axis w du
  have rv := ad_axis w dv
  have uu := (ri_double w dd).mp (aq_comm w du rd)
  have vv := (ri_double w dd).mp (aq_comm w dv rd)
  obtain ⟨z,uv⟩ := g.reversible.toProbeSum.total u v
  have sum := (ag_rows w am_refl am_refl (ri_half_unique w
    (raq_medial w uu vv uv uv ab) dd am_refl)).mp uv
  obtain ⟨h,ph,_⟩ := am_total w ru v
  obtain ⟨i,hi⟩ := g.reversible.toProbeSum.total h h
  obtain ⟨j,hj,_⟩ := am_total w ra v
  have ij := g.single (ad_right w g uu ph ph hj) hi
  have ie := ri_half_unique w (ag_distrib w vv hj hj prod) dk am_refl
  exact ⟨u,v,rv,sum,am_move w ph am_refl am_refl
    (ri_half_unique w hi dd (am_trans (am_rev ij) ie))⟩

theorem sixth_reverse (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v) :
    SixthPair Q e o v u :=
  ⟨ad_axis w pair.2.2,an_swap w pair.2.1,aq_comm w pair.2.2 pair.1⟩

theorem sixth_square (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q v b o) : am_mul Q e o u u b := by
  obtain ⟨_,sum,uv⟩ := pair
  have ru := ad_axis w uv
  obtain ⟨x,xx,_⟩ := am_total w ru u
  have add := ag_distrib w sum xx uv (am_one_right w ru)
  exact am_move w xx am_refl am_refl (am_rev ((an_group w).cancel
    (ro_back w sum neg) (an_swap w add) am_refl))

theorem sixth_cube (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q e n o) : hs_cube Q e o u n := by
  obtain ⟨b,vb⟩ := (an_group w).reversible.onto v o
  have ru := ad_axis w pair.2.2
  obtain ⟨_,ub,_⟩ := am_total w ru b
  exact ⟨b,sixth_square w pair vb,am_move w ub am_refl am_refl
    (an_unique w (ag_distrib w vb pair.2.2 ub (am_zero_right w ru)) neg)⟩

#print axioms SixthPair
#print axioms sixth_pair
#print axioms sixth_reverse
#print axioms sixth_square
#print axioms sixth_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
