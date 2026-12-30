import RHSampleMeasurements

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j k m n p q r s t u : X} {S : X → Prop}

/-- Natural powers distinguish exponents at every positive nonunit.
    Below one, compare powers of the reciprocal. -/
theorem report_power_reflect (w : rw_marked Q e o f M D P) (pn : ro_positive Q e o n)
    (ne : ¬ SameRow Q n e) (ip : rpow_at Q e o n i p) (jq : rpow_at Q e o n j q) :
    SameRow Q p q ↔ SameRow Q i j := by
  rcases ro_total w am_star_one (ro_self w pn.1) with eq|lt|gt
  · exact False.elim (ne (am_rev eq))
  · exact rpow_reflect w lt ip jq
  have rn := am_star_axis w (ro_self w pn.1)
  obtain ⟨g,rg,_,_,ng,_⟩ := am_inverse w rn pn.2
  have eg := (ro_dilate w pn (am_one_right w rn) ng).mpr gt
  obtain ⟨a,_,ia,_⟩ := rpow_total w rg (rpow_count ip)
  obtain ⟨b,_,jb,_⟩ := rpow_total w rg (rpow_count jq)
  have pa := (rpow_product w ng ip ia).mp (rpow_unit w (rpow_count ip))
  have qb := (rpow_product w ng jq jb).mp (rpow_unit w (rpow_count jq))
  refine ⟨?_,fun ij => rpow_congr w ip jq am_refl ij⟩
  intro pq
  have pb := am_move w qb (am_rev pq) am_refl am_refl
  exact (rpow_reflect w eg ia jb).mp
    ((am_cancel w (rpow_positive w pn ip).2 pa pb).mpr am_refl)

/-- Signed exponents use the existing graph r N^i = N^j, m + i = j.
    For a family of positive bases just one nonunit suffices. -/
theorem report_weight_fixed (w : rw_marked Q e o f M D P)
    (pos : ∀ n, S n → ro_positive Q e o n)
    (witness : ∃ n, S n ∧ ¬ SameRow Q n e) :
    (∀ n, S n → WeightValue Q e o n m e) ↔ SameRow Q m o := by
  constructor
  · intro all
    obtain ⟨n,hn,ne⟩ := witness
    obtain ⟨i,j,p,q,mi,ip,jq,eq⟩ := all n hn
    have pq := am_congr w am_one_left eq am_refl am_refl
    have ij := (report_power_reflect w (pos n hn) ne ip jq).mp pq
    exact (an_group w).cancel (an_swap w mi)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) i).2 (am_rev ij)
  intro mo n hn
  have rn := am_star_axis w (ro_self w (pos n hn).1)
  exact ⟨o,o,e,e,(rc_add_zero w am_refl).mpr mo,rpow_zero rn,rpow_zero rn,am_one_left⟩

/-- Let Nγ = 1, a = γ^d and r = m + d. Then b = N^r exactly when
    ba = N^m. This is the Gram correction after clearing the denominator,
    before specializing the residual b to one. -/
theorem report_residual_identity (w : rw_marked Q e o f M D P)
    (md : IntrinsicSum Q m d r) (ng : am_mul Q e o n g e)
    (ga : rpow_at Q e o g d a) (ba : am_mul Q e o b a c) :
    WeightValue Q e o n r b ↔ WeightValue Q e o n m c := by
  have rn := ad_axis w ng
  obtain ⟨p,_,dp,_⟩ := rpow_total w rn (rpow_count ga)
  have pa := (rpow_product w ng dp ga).mp (rpow_unit w (rpow_count ga))
  have ap := am_reverse w pa
  constructor
  · intro h
    obtain ⟨j,dj⟩ := (an_group w).reversible.onto d o
    have neg : WeightValue Q e o n j a :=
      ⟨d,o,p,e,an_swap w dj,dp,rpow_zero rn,ap⟩
    exact weight_value_add w h neg (ro_back w md dj) ba
  exact fun h => weight_value_add w h (weight_unsigned w rn dp) md
    (am_compose w ba ap (am_one_right w (ad_axis w ba)))

/-- For any nonzero clearing denominator d, set u = s + s*, k = du,
    m = −k and r = m + d. The cleared exponent vanishes precisely on
    the fixed line s + s* = 1. -/
theorem report_residual_zero (w : rw_marked Q e o f M D P)
    (st : IntrinsicSum Q s t u) (nd : ¬ SameRow Q d o)
    (du : am_mul Q e o d u k) (km : IntrinsicSum Q k m o) (md : IntrinsicSum Q m d r) :
    SameRow Q r o ↔ IntrinsicSum Q s t e := by
  have de := am_one_right w (ad_axis w du)
  have mk := an_swap w km
  constructor
  · intro ro
    have kd := an_unique w mk ((ag_rows w am_refl am_refl ro).mp md)
    exact (ag_rows w am_refl am_refl ((am_cancel w nd du de).mpr kd)).mp st
  intro line
  have kd := am_congr w du de am_refl ((an_group w).single st line)
  exact (an_group w).single md ((ag_rows w am_refl kd am_refl).mp mk)

/-- CDI 282 for a rational adjoint trace. Every clearing of that trace
    gives the same fixed-line test. The base family need only be positive
    and contain a nonunit, as the proof uses no operation on its labels. -/
theorem report_residual_test (w : rw_marked Q e o f M D P)
    (pos : ∀ n, S n → ro_positive Q e o n)
    (witness : ∃ n, S n ∧ ¬ SameRow Q n e)
    (st : IntrinsicSum Q s t u) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (du : am_mul Q e o d u k) (km : IntrinsicSum Q k m o) (md : IntrinsicSum Q m d r) :
    ((∀ n, S n → WeightValue Q e o n r e) ↔ IntrinsicSum Q s t e) ∧
    ((∀ n, S n → ∃ g a, am_mul Q e o n g e ∧ rpow_at Q e o g d a ∧
      WeightValue Q e o n m a) ↔ IntrinsicSum Q s t e) := by
  have eq := (report_weight_fixed (m:=r) w pos witness).trans
    (report_residual_zero w st nd du km md)
  refine ⟨eq,?_,?_⟩
  · intro all
    apply eq.mp
    intro n hn
    obtain ⟨g,a,ng,ga,ma⟩ := all n hn
    exact (report_residual_identity w md ng ga am_one_left).mpr ma
  intro line n hn
  have pn := pos n hn
  obtain ⟨g,rg,_,_,ng,_⟩ := am_inverse w (am_star_axis w (ro_self w pn.1)) pn.2
  obtain ⟨a,_,ga,_⟩ := rpow_total w rg hd
  exact ⟨g,a,ng,ga,(report_residual_identity w md ng ga am_one_left).mp (eq.mpr line n hn)⟩

/-- The denominator, signed exponents and nonunit norm are supplied
    internally. For either turn, 1 + i has norm 1 + 1. Only the trace
    s + s* must be rational, with no restriction on the skew part. -/
theorem report_residual_line (w : rw_marked Q e o f M D P) :
    (∃ i, Turn Q e o i) ∧
    ∀ i s t u, Turn Q e o i → am_star Q e o s t → IntrinsicSum Q s t u → ZRational Q e o u →
    let N := fun n => ∃ z, Gaussian Q e o i z ∧ ¬ SameRow Q z o ∧ NormAt Q e o z n
    ∃ d k m r, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ am_mul Q e o d u k ∧
      IntrinsicSum Q k m o ∧ IntrinsicSum Q m d r ∧ Whole Q e o m ∧ Whole Q e o r ∧
      ((∀ n, N n → WeightValue Q e o n r e) ↔ IntrinsicSum Q s t e) ∧
      ((∀ n, N n → ∃ g a, am_mul Q e o n g e ∧ rpow_at Q e o g d a ∧
        WeightValue Q e o n m a) ↔ IntrinsicSum Q s t e) := by
  refine ⟨turn_exists w,?_⟩
  intro i s t u hi _ st hu
  let N := fun n => ∃ z, Gaussian Q e o i z ∧ ¬ SameRow Q z o ∧ NormAt Q e o z n
  have pos : ∀ n, N n → ro_positive Q e o n := by
    rintro n ⟨z,_,nz,zn⟩
    exact ⟨ro_diag w (norm_pair_axis w zn),fun no => nz ((norm_zero w zn).mp no)⟩
  obtain ⟨z,n,_,ee,zn,atom⟩ := first_atom w hi
  have witness : ∃ n, N n ∧ ¬ SameRow Q n e :=
    ⟨n,⟨z,atom.1,atom.2.1,zn⟩,fun ne => ro_strict w (roc_next w ee) (am_rev ne)⟩
  obtain ⟨d,k,hd,nd,hk,du⟩ := hu
  obtain ⟨m,km⟩ := (an_group w).reversible.onto k o
  obtain ⟨r,md⟩ := (an_group w).reversible.toProbeSum.total m d
  have hm := whole_neg w hk km
  exact ⟨d,k,m,r,hd,nd,du,km,md,hm,whole_add w hm (.inl hd) md,
    report_residual_test w pos witness st hd nd du km md⟩

#print axioms report_power_reflect
#print axioms report_weight_fixed
#print axioms report_residual_identity
#print axioms report_residual_zero
#print axioms report_residual_test
#print axioms report_residual_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
