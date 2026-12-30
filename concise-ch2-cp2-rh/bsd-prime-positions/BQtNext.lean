import BJtReturn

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

/-- At quotient j following c, the observation is q times the total at c
    plus b + 1 copies of the scan through j. -/
theorem bqt_next (w : rw_marked Q e o f M D P) (data : BOData Q e o H)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (hm : rc_count Q e o m)
    (hc : rc_count Q e o c) (cj : IntrinsicSum Q c e j)
    (div : CountDivision Q e o q m j b) (obs : BKAt Q e o H m q u)
    (total : BOTotal Q e o H c x) (qx : am_mul Q e o q x y) :
    ∃ l t z, BOScan Q e o H o j l ∧ IntrinsicSum Q b e t ∧
      am_mul Q e o t l z ∧ IntrinsicSum Q y z u := by
  have nj := roc_live w hc cj
  have sums := bo_sum_data w data
  obtain ⟨v,more⟩ := (bo_sum_data w sums).1 j div.1 nj
  obtain ⟨r,qv,_⟩ := am_total w (cd_axis w hq) v
  obtain ⟨s,t,l,g,_,bt,st,scan,sl,ug⟩ := bor_balance w data hq nq hm div nj obs more qv
  have xl := bk_next w sums hc cj total scan more
  obtain ⟨z,tl,_⟩ := am_total w (cd_axis w (rc_succ div.2.1 bt)) l
  obtain ⟨d,ql,_⟩ := am_total w (cd_axis w hq) l
  have zg := ad_right w (an_group w) (an_swap w st) tl sl ql
  have yd := ag_distrib w xl qx ql qv
  obtain ⟨k,yz⟩ := (an_group w).reversible.toProbeSum.total y z
  have ku := (an_group w).cancel (an_swap w (defect_assoc w yz zg yd)) (an_swap w ug) am_refl
  exact ⟨l,t,z,scan,bt,tl,(ag_rows w am_refl am_refl ku).mp yz⟩

#print axioms bqt_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
