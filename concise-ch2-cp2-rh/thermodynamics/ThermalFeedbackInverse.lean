import ThermalContactCell
import RHRepeatUnordered

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- If the two output labels are in contact, the compact cube is
    adjoint to the denominator of the partner. A pole cannot give
    such contact. The converse only needs a genuine reciprocal. -/
theorem thermal_feedback_inverse (w : rw_marked Q e o f M D P)
    (ee : Q e e) (rk : Aligned Q e k) (inv : ac_recip Q e o m l) :
    Q k l ↔ am_star Q e o k m ∧ am_mul Q e o m l e := by
  constructor
  · intro hit
    have lk := w.1 k l hit
    rcases inv with ⟨_,lo⟩|ml
    · exact False.elim ((am_is_zero w).mpr lo k lk)
    have nl : ¬ SameRow Q l o := fun lo => (am_is_zero w).mpr lo k lk
    obtain ⟨s,_,ks,sk,_⟩ := am_star_total w rk
    have lm := am_reverse w ml
    obtain ⟨_,ls,_⟩ := am_total w (ad_axis w lm) s
    have eq := ap_unique w (hs_pair_product w sk ls) ((thermal_contact_one w ee).mp lk)
    exact ⟨am_star_move w ks am_refl ((am_cancel w nl ls lm).mpr eq),ml⟩
  rintro ⟨km,ml⟩
  exact w.1 l k ((thermal_contact_one w ee).mpr
    (hs_pair_product w (am_star_rev w km) (am_reverse w ml)))

/-- Equality of the two squared magnitudes forces the sum of
    the two original pairings to be zero. Cancel the common product
    from the centered identity, then cancel two. -/
theorem thermal_skew_center (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (ea : IntrinsicSum Q e a i)
    (eb : IntrinsicSum Q e b j) (iu : IntrinsicSum Q i u t) (jv : IntrinsicSum Q j v t)
    (ij : am_mul Q e o i j p) (uv : am_mul Q e o u v p) :
    IntrinsicSum Q a b o := by
  have g := an_group w
  have rt := an_sum_axis w am_unit am_unit two
  obtain ⟨n,tt,_⟩ := am_total w rt t
  obtain ⟨_,pn⟩ := g.reversible.toProbeSum.total p n
  obtain ⟨s,sum⟩ := g.reversible.toProbeSum.total i j
  obtain ⟨_,ts,_⟩ := am_total w rt s
  have equal := repeat_center w iu jv ij uv tt sum ts pn
  have st := (am_cancel w (ri_two_live w two) ts tt).mpr
    (g.cancel (an_swap w equal) pn am_refl)
  obtain ⟨q,ab⟩ := g.reversible.toProbeSum.total a b
  have tq := raq_medial w ea eb two ab ((ag_rows w am_refl am_refl st).mp sum)
  have qo := g.cancel tq (g.reversible.toProbeSum.zero g.origin t).2 am_refl
  exact (ag_rows w am_refl am_refl qo).mp ab

#print axioms thermal_feedback_inverse
#print axioms thermal_skew_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
