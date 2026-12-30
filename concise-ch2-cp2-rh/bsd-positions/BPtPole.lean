import BNgReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At the omitted prime two, a pole in the abscissa is exactly
    failure to clear the difference of the opposite ordinates by
    an odd multiplier. No reduction hypothesis is used. -/
theorem bpt_pole (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (yz : IntrinsicSum Q y z o)
    (zv : IntrinsicSum Q z v y) :
    BPoAt Q e o n n x ↔ ¬ BPoClear Q e o n v := by
  have yy : IntrinsicSum Q y y v := by
    have grp := an_group w
    obtain ⟨u,sum⟩ := grp.reversible.toProbeSum.total y y
    have zu := az_rotate w (an_swap w yz) sum (grp.reversible.toProbeSum.zero (ra_origin w) y).1
    exact (ag_rows w am_refl am_refl (grp.cancel zu zv am_refl)).mp sum
  constructor
  · rintro ⟨u,c,a,nx,hc,cu,ha,oa⟩ cv
    obtain ⟨b,cn,_⟩ := am_total w (ad_axis w cu) n
    have hb := whole_mul w hc (.inl prime.1) cn
    have eb : BPEven Q e o n b := ⟨c,hc,aq_comm w cn (cd_axis w prime.1)⟩
    obtain ⟨l,g,s,j,bb,bl,sq,gs,hj,odd,_⟩ :=
      bpo_tangent_scale w prime hA hB pt hb eb (am_compose w cn nx cu) ha oa
    obtain ⟨k,ck,_⟩ := am_total w (ad_axis w cn) v
    have by' := am_compose w cn ((ri_double w two).mpr yy) ck
    obtain ⟨r,ls,_⟩ := am_total w (am_closed w bb (ad_axis w bb)) s
    have kr := bpo_mul w prime (bpo_whole w prime hc) cv ck
    obtain ⟨d,t,hd,od,dr,ht⟩ :=
      bpo_mul w prime kr kr (aq_quad w bb sq by' by' ls)
    have br := bhc_assoc w bl ls gs
    obtain ⟨q,dj,_⟩ := am_total w (ad_axis w dr) j
    exact bp_odd_product w prime hd hj od odd dj
      (bp_even_times w eb ht (packet_commute w dr br dj))
  intro no
  exact (bpo_either w prime pt.1).resolve_right (fun cx =>
    have cy := bpo_pair_ordinate w prime hA hB pt cx
    no (bpo_add w prime cy cy yy))

#print axioms bpt_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
