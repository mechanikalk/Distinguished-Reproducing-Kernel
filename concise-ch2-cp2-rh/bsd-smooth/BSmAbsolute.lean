import BSmSize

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

/-- Use a single cutoff for the sum of the magnitudes of the large
    prime contributions. No cancellation between different primes
    is used. Inside a prime contribution the full signs are retained. -/
theorem bsm_absolute (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧
      ∀ r z n u x s, rc_count Q e o r → Within Q e o b r → am_mul Q e o r r z →
        rc_count Q e o n → Within Q e o b n → Within Q e o n z →
        BOScan Q e o (BSmSize Q e o (BLAt Q e o G
          (BFsKeep Q o (fun p => CountPrime Q e o p ∧ ¬ Within Q e o p r) (BAOnes Q e)) n)) o n u →
        am_mul Q e o m u x → am_mul Q e o n n s → Box Q e o x s := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨k,hk,dm⟩ := cd_mul w hd hm
  obtain ⟨c,hc,atD⟩ := bqr_at w data thin hk (aq_live w dm nd nm)
  obtain ⟨b,hb,sparse⟩ := bqr_sparse w hc
  refine ⟨b,hb,?_⟩
  intro r z n u x s hr br rr hn bn nz original mu sq
  obtain ⟨t,ht,nt,cover,only⟩ := bqr_cover w hr
  have read : BOScan Q e o (BSmSize Q e o (BLAt Q e o G (BFsKeep Q o (BQrOuter Q e o t) (BAOnes Q e)) n)) o n u := by
    refine bqr_scan w ?_ original
    rintro i x hi ni sn ⟨hx,y,⟨a,b,ia,ib,ab⟩,sign⟩
    have eq := bqr_outside w hr rr cover only hi ni (within_trans w sn nz)
    exact ⟨hx,y,⟨a,b,bqr_keep eq.symm ia,ib,ab⟩,sign⟩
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
  have whole : Whole Q e o u := .inl (biv_seen w read (fun _ _ _ _ _ h => h.1)).1
  obtain ⟨p,dx,_⟩ := am_total w (cd_axis w hd) x
  obtain ⟨q,_,ds⟩ := cd_mul w hd (count_mul w hn hn sq)
  have small := bqr_cost w out outer hk hl
    (fun _ _ _ _ _ _ _ hi ni ha hb hc' ka lc sum =>
      bsm_charge w hk ha ka (fun _ _ du ku =>
        bqr_charge w hc hn cn (fun d v u x y z => atD n d v u x y z hn) hi ni du hb hc' ku lc sum))
    read scan tally (am_compose w dm mu dx) la vy
  exact be_drop w hd nd (count_mul w hn hn sq) (whole_mul w (.inl hm) whole mu) dx ds
    (be_extent w (bds_harmonic_add w vs ys vy (ad_right w (an_group w) two am_one_left am_one_left ds)) small)

#print axioms bsm_absolute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
