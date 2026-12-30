import RHTraceReturn
import RHCubeFormula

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

variable {K L : X → X → X → Prop} {S : X → Prop} {h : X}

/-- Normalize any realization and compare its continuant with the trace. -/
theorem diamond_value (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qp : am_mul Q e o q p b)
    (rz : Aligned Q e z) (tr : PairTrace Q e o n m z t)
    (path : Via Q e o S K L z p b y k) :
    ∃ Y, am_mul Q e o b y Y ∧ ContinuantTwo Q e o n m z Y ∧ IntrinsicSum Q t m Y := by
  obtain ⟨Y,mul,cy⟩ := diamond_formula w pin hi eq k' l' hp hq pn qm qp path
  obtain ⟨a,d,c,u,l,na,md,ad,eu,cz,lu⟩ := tr
  have da := aq_comm w ad (an_sum_axis w (norm_aligned w qm) rz md)
  obtain ⟨_,_,mul',cd,gu⟩ := via_formula w pin hi eq k' l' hp hq pn qm qp na md da eu path
  have sum := trace_offset w md cd gu cz lu
  exact ⟨Y,mul,cy,(ag_rows w am_refl am_refl (am_congr w mul' mul am_refl am_refl)).mp sum⟩

/-- At shift minus one the second norm minus one is the gap. The
    first norm multiplies this gap. No division by the gap is needed. -/
theorem diamond_gap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qp : am_mul Q e o q p b)
    (neg : IntrinsicSum Q e z o) (path : Via Q e o S K L z p b y k) :
    ∃ Y a, am_mul Q e o b y Y ∧ IntrinsicSum Q a e m ∧ am_mul Q e o n a Y := by
  have rz := az_diff_axis w am_unit (am_null w) neg
  obtain ⟨a,_,na,_⟩ := ah_sum w (norm_aligned w pn) rz
  obtain ⟨d,rd,md,_⟩ := ah_sum w (norm_aligned w qm) rz
  obtain ⟨c,da,_⟩ := am_total w rd a
  obtain ⟨Y,g,by',cd,go⟩ := via_formula w pin hi eq k' l' hp hq pn qm qp na md da neg path
  have ae := ro_back w na (an_swap w neg)
  have de := ro_back w md (an_swap w neg)
  obtain ⟨_,nd,_⟩ := am_total w (norm_aligned w pn) d
  have ca := ag_distrib w ae da (am_one_right w rd) (aq_comm w nd rd)
  have both := (an_group w).single ca cd
  have gy := (rc_add_zero w am_refl).mp go
  exact ⟨Y,d,by',de,am_move w nd am_refl am_refl (am_trans both gy)⟩

/-- At shift zero the common trace is the norm of the endpoint plus one. -/
theorem diamond_zero (w : rw_marked Q e o f M D P)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (pq : am_mul Q e o p q b)
    (bc : NormAt Q e o b c) (tr : PairTrace Q e o n m o t) :
    IntrinsicSum Q c e t := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact trace_value w tr (zero n).2 (zero m).2 (norm_mul w pn qm pq bc) (zero e).2 (zero c).2

/-- The two amplitudes coincide exactly for equal prime norms.
    The intermediate images need not coincide. -/
theorem diamond_equal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qp : am_mul Q e o q p b)
    (rz : Aligned Q e z) (first : Via Q e o S K L z p b x h) (second : Via Q e o S K L z q b y k) :
    SameRow Q x y ↔ n=m := by
  have rn := norm_aligned w pn
  have rm := norm_aligned w qm
  obtain ⟨t,_,test⟩ := trace_total w pin rn rm rz
  have tr := (test t).mpr rfl
  obtain ⟨_,bx,_,tm⟩ := diamond_value w pin hi eq k' l' hp hq pn qm qp rz tr first
  have pq := aq_comm w qp (gaussian_axis w hp.1)
  obtain ⟨_,by',_,tn⟩ := diamond_value w pin hi eq k' l' hq hp qm pn pq rz (trace_swap w rm rz tr) second
  have nb := fun ho => ((am_zero w qp).mp ho).elim hq.2.1 hp.2.1
  apply (am_cancel w nb bx by').trans
  constructor
  · exact fun rows => pin (rw_exact pin rm) ((an_group w).cancel tn tm (am_rev rows))
  rintro rfl
  exact (an_group w).single tm tn

/-- Both routes exist, including when the two names or unit classes coincide. -/
theorem diamond_orders (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m)
    (qp : am_mul Q e o q p b)
    (rz : Aligned Q e z) :
    ∃ x h y k, Via Q e o S K L z p b x h ∧ Via Q e o S K L z q b y k ∧
      (SameRow Q x y ↔ n=m) := by
  obtain ⟨a,ra,na,_⟩ := ah_sum w (norm_aligned w pn) rz
  obtain ⟨c,rc,mc,_⟩ := ah_sum w (norm_aligned w qm) rz
  obtain ⟨d,ez⟩ := (an_group w).reversible.toProbeSum.total e z
  obtain ⟨_,ca,_⟩ := am_total w rc a
  obtain ⟨x,h,_,_,left,_⟩ := ordered_path w pin hi eq k' l' rz hp hq pn qm qp na mc ca ez
  obtain ⟨y,k,_,_,right,_⟩ := ordered_path w pin hi eq k' l' rz hq hp qm pn
    (aq_comm w qp (gaussian_axis w hp.1)) mc na (aq_comm w ca ra) ez
  exact ⟨x,h,y,k,left,right,diamond_equal w pin hi eq k' l' hp hq pn qm qp rz left right⟩

#print axioms diamond_value
#print axioms diamond_gap
#print axioms diamond_zero
#print axioms diamond_equal
#print axioms diamond_orders
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
