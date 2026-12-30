import BYwLift1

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Both candidate negative terms are tested on the same exponent.
    Their allowances are c v and c (2v). The omitted reading r uses
    at most m (2v). Thus a coefficient h ≤ q costs at most
    (qc + 2c + 2m)v in total. -/
theorem byw_lift_charge (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hq : Within Q e o h q) (hj : rc_count Q e o j)
    (hv : rc_count Q e o v) (hx : rc_count Q e o x)
    (qc : am_mul Q e o q c k) (cb : am_mul Q e o c b l)
    (mb : am_mul Q e o m b d) (kl : IntrinsicSum Q k l j) (jd : IntrinsicSum Q j d s)
    (bv : am_mul Q e o b v a) (cv : am_mul Q e o c v x) (ca : am_mul Q e o c a y)
    (ma : am_mul Q e o m a t) (rt : Within Q e o r t) (sv : am_mul Q e o s v z) :
    ∃ α β γ, am_mul Q e o h x α ∧ IntrinsicSum Q α y β ∧
      IntrinsicSum Q β r γ ∧ Within Q e o γ z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨α,_,hx'⟩ := cd_mul w hh hx
  obtain ⟨β,ay⟩ := plus α y
  obtain ⟨γ,br⟩ := plus β r
  obtain ⟨u,xq,_⟩ := am_total w (cd_axis w hx) q
  obtain ⟨g,_,jv⟩ := cd_mul w hj hv
  have au := be_mono w hx hq (aq_comm w hx' (cd_axis w hx)) xq
  have kv := am_compose w qc cv (aq_comm w xq (ad_axis w qc))
  have ug := ad_right w (an_group w) kl kv (am_compose w cb bv ca) jv
  exact ⟨α,β,γ,hx',ay,br,bds_harmonic_add w (bds_harmonic_add w au (bo_inside w) ay ug)
    rt br (ad_right w (an_group w) jd jv (am_compose w mb bv ma) sv)⟩

/-- If both adjusted later readings were nonnegative, the exact
    two-layer identity would put a nonnegative count below p u < 0. -/
theorem byw_lift_force (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hh : rc_count Q e o h) (hc : rc_count Q e o c)
    (yc : IntrinsicSum Q y c u) (neg : Smaller Q e o u o)
    (py : am_mul Q e o p y d) (hx : am_mul Q e o h x a)
    (dr : IntrinsicSum Q d r g) (az : IntrinsicSum Q a z g)
    (hi : am_mul Q e o h i α) (aj : IntrinsicSum Q α j β)
    (br : IntrinsicSum Q β r γ) (gc : Within Q e o γ c)
    (xi : IntrinsicSum Q x i k) (zj : IntrinsicSum Q z j l)
    (hk : rc_count Q e o k) (hl : rc_count Q e o l) : False := by
  obtain ⟨m,hm,hm'⟩ := cd_mul w hh hk
  obtain ⟨n,ml⟩ := (an_group w).reversible.toProbeSum.total m l
  have gb := bp_grid w (ag_distrib w xi hx hi hm') zj ml az aj
  have dn := az_rotate w dr (an_swap w br) gb
  obtain ⟨s,_,pc⟩ := cd_mul w hp.1 hc
  obtain ⟨v,pu,_⟩ := am_total w (cd_axis w hp.1) u
  have cs := bmo_mul w (count_one w) hc (be_pos w hp.1 hp.2.1) (bo_inside w) am_one_left pc
  have nv := bds_harmonic_add w (bo_inside w) (within_trans w gc cs) dn (ag_distrib w yc py pc pu)
  obtain ⟨t,ht,nt,ut⟩ := neg
  obtain ⟨b,hb,pt⟩ := cd_mul w hp.1 ht
  exact blj_conflict w (count_add w hm hl ml) (bh_then w nv
    ⟨b,hb,aq_live w pt hp.2.1 nt,ag_distrib w ut pu pt (am_zero_right w (cd_axis w hp.1))⟩)

#print axioms byw_lift_charge
#print axioms byw_lift_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
