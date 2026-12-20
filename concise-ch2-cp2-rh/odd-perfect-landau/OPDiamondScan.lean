import OPRowScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- A diamond recovers the full scan. The shared trace occurs twice
    in the two outputs and once in the scan. -/
theorem op_diamond_scan (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (ne : ¬ SameRow Q p q)
    (hg : PrimeEquation Q e o i g) (hh : PrimeEquation Q e o i h)
    (gp : NormAt Q e o g p) (hq' : NormAt Q e o h q)
    (gh : am_mul Q e o g h b) (bv : NormAt Q e o b v) (read : DivisorRead Q e o v c s) :
    ∃ t, PairTrace Q e o p q o t ∧ IntrinsicSum Q v e t ∧
      (∃ x j, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g b x j) ∧
      (∃ y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h b y k) ∧
      ∀ x j y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o g b x j →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) o h b y k →
        (¬ SameRow Q x y) ∧ ∃ A B C, am_mul Q e o b x A ∧ am_mul Q e o b y B ∧
          IntrinsicSum Q A B C ∧ IntrinsicSum Q t s C := by
  obtain ⟨t,_,tr,_,left,right,all⟩ := op_row_diamond w hi (am_null w) hg hh gp hq' gh
  have ve := diamond_zero w gp hq' gh bv tr
  refine ⟨t,tr,ve,left,right,?_⟩
  intro x j y k path other
  obtain ⟨same,A,B,bx,by',tq,tp⟩ := all x j y k path other
  have pq := norm_mul w gp hq' gh bv
  obtain ⟨_,l,base,_⟩ := divisor_read_exists w hp.1 hp.2.1
  have pe := (divisor_prime w hp base).2
  obtain ⟨a,ql,_⟩ := am_total w (cd_axis w hq.1) l
  have vq := ag_distrib w pe (aq_comm w pq (cd_axis w hq.1)) (am_one_right w (cd_axis w hq.1)) ql
  have ae := raq_medial w ve ((an_group w).reversible.toProbeSum.zero (ra_origin w) q).2
    vq ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 tq
  have ap := op_append_scan w hq (op_distinct_free w hp hq ne) pq base read pe ql ae
  obtain ⟨C,ab⟩ := (an_group w).reversible.toProbeSum.total A B
  exact ⟨fun xy => ne (same.mp xy),A,B,C,bx,by',ab,az_rotate w tp (an_swap w ap) (an_swap w ab)⟩

#print axioms op_diamond_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
