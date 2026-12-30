import BPoFree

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Compare two denominators in the span of x, retaining their exact
    powers of two. The additional whole multiplier c must be odd. -/
def BPoRatio (Q : X → X → Prop) (e o A B n x d : X) : Prop :=
  ∃ z b a c t u v, BUSpan Q e o A B (fun _ => False) x z ∧
    Whole Q e o b ∧ BPEven Q e o n b ∧ am_mul Q e o b x a ∧
    Whole Q e o a ∧ ¬ BPEven Q e o n a ∧ Whole Q e o c ∧ ¬ BPEven Q e o n c ∧
    am_mul Q e o b d t ∧ am_mul Q e o t c u ∧ am_mul Q e o u z v ∧
    Whole Q e o v ∧ ¬ BPEven Q e o n v

theorem bpo_power (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (nn : am_mul Q e o n n j)
    (pow : rpow_at Q e o j i d) : ∃ l, rpow_at Q e o n l d := by
  obtain ⟨_,_,pk,_⟩ := rpow_total w (cd_axis w prime.1) (rpow_count pow)
  obtain ⟨l,ii⟩ := (an_group w).reversible.toProbeSum.total i i
  exact ⟨l,rpow_add w pk pk ii ((rpow_product w nn pk pk).mp pow)⟩

/-- Each repetition of the original tangent increases the exact
    denominator ratio at two by four. No bound on the odd part is needed. -/
theorem bpo_ratio (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (nn : am_mul Q e o n n j) (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BPoFamily Q e o A B n n x) (pow : rpow_at Q e o j i d) :
    BPoRatio Q e o A B n x d := by
  refine rpow_induct pow (fun _ D => BPoRatio Q e o A B n x D) ?_ ?_
  · intro _ D _ de
    obtain ⟨u,c,a,nx,hc,cu,ha,oa⟩ := pt.2
    obtain ⟨b,cn,_⟩ := am_total w (ad_axis w cu) n
    have hb := whole_mul w hc (.inl prime.1) cn
    have be := am_one_right w (am_star_axis w (whole_real w hb))
    exact ⟨x,b,a,e,b,b,a,bu_seed,hb,⟨c,hc,aq_comm w cn (ad_axis w nx)⟩,
      am_compose w cn nx cu,ha,oa,.inl (count_one w),bp_odd_one w prime,
      am_move w be am_refl (am_rev de) am_refl,be,am_compose w cn nx cu,ha,oa⟩
  rintro _ _ D E old ⟨z,b,a,c,t,u,v,xz,hb,eb,bx,ha,oa,hc,oc,bd,tc,uz,hv,ov⟩ _ jd
  obtain ⟨l,read⟩ := bpo_power w prime nn old
  have hd := (tally_input w ((multiplicity_power w prime read n).1 am_refl)).1
  have hu := whole_mul w (whole_mul w hb (.inl hd) bd) hc tc
  have eu := bp_even_times w (bp_even_times w eb (.inl hd) bd) hc tc
  obtain ⟨y,zy⟩ := xz _ (bu_live_closed w) (fun _ h => h.elim) pt.1
  obtain ⟨Z,g,r,s,H,line,_,hH,oH,jH,ug,rZ,hs,os⟩ :=
    bpo_tangent w two prime nn hA hB zy hu eu uz hv ov
  obtain ⟨T,bE,_⟩ := am_total w (ad_axis w bd) E
  obtain ⟨C,cH,_⟩ := am_total w (am_star_axis w (whole_real w hc)) H
  have tj := am_compose w bd (aq_comm w jd (cd_axis w hd)) bE
  exact ⟨Z,b,a,C,T,r,s,fun _ closed sub seed =>
      closed.2.2 z z Z (xz _ closed sub seed) (xz _ closed sub seed) line,
    hb,eb,bx,ha,oa,whole_mul w hc hH cH,bp_odd_product w prime hc hH oc oH cH,
    bE,aq_quad w tc jH tj cH ug,rZ,hs,os⟩

#print axioms BPoRatio
#print axioms bpo_power
#print axioms bpo_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
