import BSDCell
import BSDCoefficient
import CountQuadratic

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


/-- Among Gaussian prime endpoints the norm-two test fixes the associate
    class. The two factors of 2 are themselves related by the turn. -/
theorem bsd_class (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ei : IntrinsicSum Q e i p)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (hq : PrimeEquation Q e o i q) (qm : NormAt Q e o q m) :
    SameRow Q m n ↔ Associate Q e o i p q := by
  refine ⟨?_,fun pq => norm_unique w qm (hj_same_norm w hi pn hq.1 pq)⟩
  intro mn
  obtain ⟨r,pr,prod⟩ := pn
  obtain ⟨s,qs,sm⟩ := qm
  have hr := gaussian_star w hi hp.1 pr
  have divides : Divides Q e o i q n :=
    ⟨s,gaussian_star w hi hq.1 qs,am_move w sm am_refl am_refl mn⟩
  apply associate_back w
  apply (prime_match w hi hq hp).mp
  rcases hj_prime_divides_product w hi hq hp.1 hr prod divides with qp|qr
  · exact qp
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨b,ej⟩ := (an_group w).reversible.toProbeSum.total e j
  have br := am_star_congr w (ap_star_add w am_star_one ij ei ej) pr am_refl
  obtain ⟨u,iu,_⟩ := am_total w (turn_axis w hi) r
  have sum := ag_distrib w ((ag_rows w am_refl am_refl br).mp ej)
    (am_one_right w (turn_axis w hi)) (turn_star w hi ij).2 iu
  have ip := am_move w iu am_refl am_refl ((an_group w).single sum (an_swap w ei))
  exact divides_trans w hi qr ⟨i,gaussian_turn w hi,aq_comm w ip (gaussian_axis w hr)⟩

/-- A single observed split is a test for any competing prime. No
    compatibility of the trace with the split is built into the input. -/
theorem bsd_select (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (two : IntrinsicSum Q e e n)
    (ei : IntrinsicSum Q e i p) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (xy : ap_value Q e o x y a) (hidden : BSDHidden Q K L x y)
    (hq : PrimeEquation Q e o i q) :
    ProbeTrace Q e o K L i a q o ↔ Associate Q e o i p q := by
  obtain ⟨m,qm,_⟩ := gaussian_norm w hi hq.1
  obtain ⟨z,aa,_⟩ := am_total w xy.1 a
  obtain ⟨j,nj⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨r,er⟩ := (an_group w).reversible.toProbeSum.total e m
  have root := (bsd_hidden w kc lc xy aa two nj).mp hidden
  refine (hj_trace w kc lc hi hq qm aa er).trans
    (Iff.trans ?_ (bsd_class w hi ei hp pn hq qm))
  constructor
  · exact fun rz => (an_group w).cancel er (an_swap w nj)
      (an_unique w (an_swap w rz) (an_swap w root))
  intro mn
  exact (ag_rows w ((an_group w).single (an_swap w nj)
    ((ag_rows w am_refl mn am_refl).mp er)) am_refl am_refl).mp root

#print axioms bsd_class
#print axioms bsd_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
