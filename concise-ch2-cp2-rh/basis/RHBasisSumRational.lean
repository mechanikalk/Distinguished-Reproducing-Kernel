import RHBasisCore
import RHZonalDenominator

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
variable {I J : X → Prop} {H G : (X → X → Prop) → X → Prop} {A B : X → X → Prop}

/-- Clear a rational denominator to a signed count before dividing.
    In the negative case move the sign from denominator to numerator. -/
theorem basis_sum_div (w : rw_marked Q e o f M D P)
    (hd : ZRational Q e o d) (nd : ¬ SameRow Q d o)
    (hn : ZRational Q e o n) (prod : am_mul Q e o d x n) : ZRational Q e o x := by
  obtain ⟨a,m,ha,na,hm,ad⟩ := hd
  obtain ⟨b,an',_⟩ := am_total w (ad_axis w ad) n
  have nm := aq_live w ad na nd
  have mx := am_compose w ad prod an'
  have hb := zr_mul w (zr_whole w (.inl ha)) hn an'
  rcases hm with pos|⟨q,hq,qm⟩
  · exact zr_div w pos nm hb mx
  have nq := fun qo => nm ((rc_add_zero w qo).mp (an_swap w qm))
  obtain ⟨t,qx,_⟩ := am_total w (am_star_axis w (rc_self w hq)) x
  have bt := ad_right w (an_group w) (an_swap w qm) mx qx am_zero_left
  exact zr_div w hq nq (zr_neg w hb bt) qx

/-- One positive count clears all entries of a rational coefficient
    vector, including the empty family. -/
theorem basis_sum_common (w : rw_marked Q e o f M D P)
    (s : IndexSum Q o I H) (vec : BasisVector Q e o I A) :
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ i a, I i → A i a → ∃ n, Whole Q e o n ∧ am_mul Q e o d a n := by
  refine zr_index_denominator w (A:=A) s ?_
  intro j hj
  obtain ⟨⟨a,ja⟩,rat,unique⟩ := vec j hj
  exact ⟨a,rat a ja,fun b jb => unique b a jb ja⟩

/-- Rational summands give a rational sum for each enumeration. -/
theorem basis_sum_rational (w : rw_marked Q e o f M D P)
    (s : IndexSum Q o I H) (rat : ∀ i a, I i → A i a → ZRational Q e o a)
    (x : H A b) : ZRational Q e o b := by
  refine s (fun S F => (∀ i a, S i → A i a → ZRational Q e o a) →
    ∀ y, F A y → ZRational Q e o y) ?_ ?_ rat b x
  · intro _ y hy
    cases hy
    exact zr_whole w (.inl (rc_null am_refl))
  rintro S F i ih _ all y ⟨u,v,hu,hv,uv⟩
  exact zr_add w (ih (fun j a hj => all j a (.inl hj)) u hu) (all i v (.inr rfl) hv) uv

#print axioms basis_sum_div
#print axioms basis_sum_common
#print axioms basis_sum_rational
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
