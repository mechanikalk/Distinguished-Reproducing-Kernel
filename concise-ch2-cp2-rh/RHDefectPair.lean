import RHLocalFactor
import RHBalance
import RHPrimeStar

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

variable {A B J T N : X}

/-- A pair on the scalar axis has real sum and real product exactly
    when conjugation fixes both entries or exchanges them. -/
theorem real_fibre (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rb : Aligned Q e b) (ab : IntrinsicSum Q a b s) (prod : am_mul Q e o a b t) :
    (am_star Q e o s s ∧ am_star Q e o t t) ↔
    (am_star Q e o a a ∧ am_star Q e o b b) ∨ am_star Q e o a b := by
  constructor
  · rintro ⟨ss,tt⟩
    obtain ⟨u,_,au,_⟩ := am_star_total w (ad_axis w prod)
    obtain ⟨v,rv,bv,_⟩ := am_star_total w rb
    obtain ⟨r,uv⟩ := (an_group w).reversible.toProbeSum.total u v
    have rs := am_star_congr w (ap_star_add w au bv ab uv) ss am_refl
    have us := (ag_rows w am_refl am_refl rs).mp uv
    have vu := aq_comm w (mul_star w prod au bv tt) rv
    rcases sum_product_fibre w pin (am_star_axis w ss) ab us prod vu with eq|eq
    · subst u
      exact .inl ⟨au,ro_difference w au ss ab⟩
    subst v
    exact .inr (am_star_rev w bv)
  rintro (⟨aa,bb⟩|pair)
  · exact ⟨ap_star_add w aa bb ab ab,ac_star_product w aa bb prod prod⟩
  exact ⟨ap_star_add w pair (am_star_rev w pair) ab (an_swap w ab),
    ac_star_product w pair (am_star_rev w pair) prod (aq_comm w prod rb)⟩

/-- Subtracting the real baseline n+1 leaves the same reality test. -/
theorem defect_real (w : rw_marked Q e o f M D P)
    (nn : am_star Q e o n n) (nz : IntrinsicSum Q n z j) (ja : IntrinsicSum Q j e A) :
    am_star Q e o z z ↔ am_star Q e o A A :=
  ⟨fun h => ap_star_add w (ap_star_add w nn h nz nz) am_star_one ja ja,
    fun h => ro_difference w nn (ro_difference w am_star_one h (an_swap w ja)) nz⟩

theorem split_real (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (nn : am_star Q e o n n) (rb : Aligned Q e b) (sp : SplitAt Q e o n z a b) :
    am_star Q e o z z ↔ (am_star Q e o a a ∧ am_star Q e o b b) ∨ am_star Q e o a b := by
  obtain ⟨prod,_,_,nz,ja,ab⟩ := sp
  exact (defect_real w nn nz ja).trans
    (Iff.trans ⟨fun h => ⟨h,nn⟩,fun h => h.1⟩ (real_fibre w pin rb ab prod))

/-- The two one-step readings are A and B. The diamond supplies T=AB−n−m.
    Reality of the sum and the diamond trace leaves only the exchange case
    in addition to individual reality of the two defects. -/
theorem diamond_real (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (nn : am_star Q e o n n) (mm : am_star Q e o m m)
    (nz : IntrinsicSum Q n z j) (ja : IntrinsicSum Q j e A)
    (mt : IntrinsicSum Q m t k) (kb : IntrinsicSum Q k e B)
    (ra : Aligned Q e A) (ba : am_mul Q e o B A J) (nm : IntrinsicSum Q n m N)
    (tr : IntrinsicSum Q T N J) (sum : IntrinsicSum Q A B s) :
    (am_star Q e o s s ∧ am_star Q e o T T) ↔
    (am_star Q e o z z ∧ am_star Q e o t t) ∨ am_star Q e o A B := by
  have ns := ap_star_add w nn mm nm nm
  have test := real_fibre w pin ra (an_swap w sum) ba
  constructor
  · rintro ⟨ss,tt⟩
    rcases test.mp ⟨ss,ap_star_add w tt ns tr tr⟩ with ⟨bb,aa⟩|bs
    · exact .inl ⟨(defect_real w nn nz ja).mpr aa,(defect_real w mm mt kb).mpr bb⟩
    exact .inr (am_star_rev w bs)
  intro h
  have out := test.mpr (h.elim (fun pair => .inl
    ⟨(defect_real w mm mt kb).mp pair.2,(defect_real w nn nz ja).mp pair.1⟩)
    (fun pair => .inr (am_star_rev w pair)))
  exact ⟨out.1,ro_difference w ns out.2 (an_swap w tr)⟩

#print axioms real_fibre
#print axioms defect_real
#print axioms split_real
#print axioms diamond_real
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
