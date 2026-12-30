import BQrBudget
import BQrCost
import BQrSparse
import BQrAt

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

/-- A single cutoff works as the support moves with the endpoint.
    The spacing-one copies at all fresh primes have disjoint sets
    of multiples through the square. Their finite-prefix costs are
    paid for by the sparse count, independently of those primes. -/
theorem bqr_bound (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧
      ∀ r z t n u x s, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
        rc_count Q e o t → ¬ SameRow Q t o → BACovers Q e o r t →
        rc_count Q e o n → Within Q e o b n → Within Q e o n z →
        BOScan Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n) o n u →
        am_mul Q e o m u x → am_mul Q e o n n s → Box Q e o x s := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨k,hk,dm⟩ := cd_mul w hd hm
  obtain ⟨c,hc,atD⟩ := bqr_at w data thin hk (aq_live w dm nd nm)
  obtain ⟨b,hb,sparse⟩ := bqr_sparse w hc
  refine ⟨b,hb,?_⟩
  intro r z t n u x s hr br rr ht nt cover hn bn nz read mu sq
  have outer := bfs_keep w (ba_ones w) (bqr_test w ht nt)
  have out := bl_at_data w (ba_ones w) outer hn
  obtain ⟨v,scan⟩ := bo_exists w out (rc_null am_refl) hn
  obtain ⟨a,tally⟩ := bo_exists w outer (rc_null am_refl) hn
  obtain ⟨l,hl,cn⟩ := cd_mul w hc hn
  obtain ⟨g,ca,_⟩ := am_total w (cd_axis w hc) a
  obtain ⟨y,ng,_⟩ := am_total w (cd_axis w hn) g
  have la := am_compose w (aq_comm w cn (cd_axis w hn)) ca ng
  have vs := bqr_budget w hr rr ht nt cover hn nz sq scan
  have ys := be_mono w hn (sparse r t n a g hr br cover hn bn tally ca) ng sq
  obtain ⟨j,vy⟩ := (an_group w).reversible.toProbeSum.total v y
  have whole := bo_signed w (bl_at_data w data outer hn) read
  obtain ⟨p,dx,_⟩ := am_total w (cd_axis w hd) x
  obtain ⟨q,_,ds⟩ := cd_mul w hd (count_mul w hn hn sq)
  have small := bqr_cost w out outer hk hl
    (fun _ _ _ _ _ _ _ => bqr_charge w hc hn cn (fun d v u x y z => atD n d v u x y z hn))
    read scan tally (am_compose w dm mu dx) la vy
  exact be_drop w hd nd (count_mul w hn hn sq) (whole_mul w (.inl hm) whole mu) dx ds
    (be_extent w (bds_harmonic_add w vs ys vy (ad_right w (an_group w) two am_one_left am_one_left ds)) small)

#print axioms bqr_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
