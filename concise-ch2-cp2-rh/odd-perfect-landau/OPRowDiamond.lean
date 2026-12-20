import OPRowPacket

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

/-- Both equations use the same trace. Every path in this order
    gives the trace plus the last norm after scaling. -/
theorem op_row_via (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rz : Aligned Q e z) (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (pq : am_mul Q e o p q b)
    (tr : PairTrace Q e o n m z t) :
    (∃ x h, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h) ∧
    ∀ x h, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h →
      ∃ Y, am_mul Q e o b x Y ∧ IntrinsicSum Q t m Y := by
  have pe := am_one_right w (gaussian_axis w hp.1)
  have qp := aq_comm w pq (gaussian_axis w hq.1)
  constructor
  · obtain ⟨u,h,fst⟩ := op_step_exists w hi rz (unit_one w hi).1 (am_one_live w) hp pe e e
    obtain ⟨x,j,snd⟩ := op_step_exists w hi rz hp.1 hp.2.1 hq qp u h
    exact ⟨x,j,u,h,fst,snd⟩
  rintro x h ⟨_,_,fst,snd⟩
  obtain ⟨_,_,pu,ph,one⟩ := op_step_scale w hi hp pn pe am_one_left am_one_left fst
  obtain ⟨Y,_,bx,_,two⟩ := op_step_scale w hi hq qm qp pu ph snd
  obtain ⟨_,_,_,_,_,nz,mz,ab,ez,cz,ld⟩ := tr
  have ba := aq_comm w ab (an_sum_axis w (norm_aligned w qm) rz mz)
  obtain ⟨_,cb,gd⟩ := two_formula w nz mz ba ez one two
  exact ⟨Y,bx,trace_offset w mz cb gd cz ld⟩

/-- For arbitrary realizations of the two orders at a given product,
    their unscaled amplitudes agree exactly when the norm rows agree. -/
theorem op_row_diamond (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rz : Aligned Q e z) (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (pq : am_mul Q e o p q b) :
    ∃ t, Aligned Q e t ∧ PairTrace Q e o n m z t ∧ PairTrace Q e o m n z t ∧
      (∃ x h, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h) ∧
      (∃ y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q b y k) ∧
      ∀ x h y k, Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z p b x h →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) z q b y k →
        (SameRow Q x y ↔ SameRow Q n m) ∧
        ∃ X' Y, am_mul Q e o b x X' ∧ am_mul Q e o b y Y ∧
          IntrinsicSum Q t m X' ∧ IntrinsicSum Q t n Y := by
  obtain ⟨a,ra,nz,_⟩ := ah_sum w (norm_aligned w pn) rz
  obtain ⟨d,rd,mz,_⟩ := ah_sum w (norm_aligned w qm) rz
  obtain ⟨c,ad,_⟩ := am_total w ra d
  obtain ⟨u,ru,ez,_⟩ := ah_sum w am_unit rz
  obtain ⟨l,rl,cz,_⟩ := ah_sum w (am_closed w ad rd) rz
  obtain ⟨t,rt,lu,_⟩ := ah_sum w rl ru
  have tr : PairTrace Q e o n m z t := ⟨a,d,c,u,l,nz,mz,ad,ez,cz,lu⟩
  have back := trace_swap w (norm_aligned w qm) rz tr
  obtain ⟨left,first⟩ := op_row_via w hi rz hp hq pn qm pq tr
  obtain ⟨right,last⟩ := op_row_via w hi rz hq hp qm pn (aq_comm w pq (gaussian_axis w hq.1)) back
  refine ⟨t,rt,tr,back,left,right,?_⟩
  intro x h y k path other
  obtain ⟨X',bx,tm⟩ := first x h path
  obtain ⟨Y,by',tn⟩ := last y k other
  refine ⟨?_,X',Y,bx,by',tm,tn⟩
  apply (am_cancel w (aq_live w pq hp.2.1 hq.2.1) bx by').trans
  exact ⟨fun rows => (an_group w).cancel tn tm (am_rev rows),
    fun nm => (an_group w).single tm ((ag_rows w am_refl nm am_refl).mp tn)⟩

#print axioms op_row_via
#print axioms op_row_diamond
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
