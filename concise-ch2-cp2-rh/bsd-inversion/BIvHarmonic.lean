import BIvBudget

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

/-- The already used unit scan with one common clearing l.
    Its reading h is l times the sum of the reciprocals through n. -/
def BIvHarmonic (Q : X → X → Prop) (e o n l h : X) : Prop :=
  rc_count Q e o l ∧ ¬ SameRow Q l o ∧ rc_count Q e o h ∧
    ∃ H, BOData Q e o H ∧
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
        H i y → rc_count Q e o y ∧ am_mul Q e o i y l) ∧
      BOScan Q e o H o n h

theorem biv_supply (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ l h, BIvHarmonic Q e o n l h := by
  obtain ⟨l,hl,nl,all⟩ := count_common_multiple w hn
  let H := fun i y => BOScan Q e o (BKStride Q e o (BAOnes Q e) i) o l y
  have data : BOData Q e o H := bk_scan_data (R':=BKStride Q e o (BAOnes Q e)) w
    (fun _ => bk_stride w (ba_ones w)) (fun _ => bk_column w (ba_ones w)) hl
  have rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      H i y → rc_count Q e o y ∧ am_mul Q e o i y l := by
    intro i y hi ni lim read
    obtain ⟨q,hq,iq⟩ := all i hi ni lim
    have yq := ba_triangle_scan w (bds_stride w (ba_ones w) hi ni hq iq read)
    exact ⟨count_move w hq (am_rev yq),am_move w iq am_refl (am_rev yq) am_refl⟩
  obtain ⟨h,scan⟩ := bo_exists w data (rc_null am_refl) hn
  exact ⟨l,h,hl,nl,(biv_seen w scan (fun i y hi ni lim iy =>
    (rule i y hi ni lim iy).1)).1,H,data,rule,scan⟩

theorem biv_prefix (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hN : rc_count Q e o N) (lim : Within Q e o n N)
    (full : BIvHarmonic Q e o N l h) :
    ∃ u, BIvHarmonic Q e o n l u ∧ Within Q e o u h := by
  obtain ⟨hl,nl,_,H,data,rule,scan⟩ := full
  obtain ⟨u,old⟩ := bo_exists w data (rc_null am_refl) hn
  have sub := fun i y hi ni bound => rule i y hi ni (within_trans w bound lim)
  have hu := (biv_seen w old (fun i y hi ni bound iy => (sub i y hi ni bound iy).1)).1
  obtain ⟨d,hd,nd⟩ := lim
  obtain ⟨v,_,_,hv,uv,_⟩ := bds_harmonic_block w data hn hN hl rule old hd nd (bo_inside w) scan
  exact ⟨u,⟨hl,nl,hu,H,data,sub,old⟩,v,hv,uv⟩

/-- Once the index is large enough, every choice of clearing
    recovers enough copies of the unit to cover a fixed early cost. -/
theorem biv_late (w : rw_marked Q e o f M D P) (hc : rc_count Q e o c) :
    ∃ b, rc_count Q e o b ∧ ∀ N l h x, rc_count Q e o N → Within Q e o b N →
      BIvHarmonic Q e o N l h → am_mul Q e o l c x → Within Q e o x h := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,cc⟩ := plus c c
  obtain ⟨b,hb,_,lower⟩ := bds_harmonic w (count_add w hc hc cc)
  refine ⟨b,hb,?_⟩
  intro N l h x hN lim full lc
  obtain ⟨u,⟨hl,_,hu,H,data,rule,old⟩,uh⟩ := biv_prefix w hb hN lim full
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨p,xx⟩ := plus x x
  obtain ⟨z,uu⟩ := plus u u
  have dx := (ri_double w two).mpr xx
  have jl := am_compose w ((ri_double w two).mpr cc) (aq_comm w lc (cd_axis w hc)) dx
  have pz := lower H l u p data hl rule old jl z uu
  exact within_trans w (be_order w (rc_succ (count_one w) two) (ri_two_live w two)
    (count_mul w hl hc lc) hu dx ((ri_double w two).mpr uu) pz) uh

#print axioms BIvHarmonic
#print axioms biv_supply
#print axioms biv_prefix
#print axioms biv_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
