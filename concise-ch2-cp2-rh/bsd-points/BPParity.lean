import BPThree
import CountEuclid

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n a b c : X}

/-- Multiples on the signed rows. The parity test uses the doubled unit for n. -/
def BPEven (Q : X → X → Prop) (e o n a : X) : Prop :=
  ∃ u, Whole Q e o u ∧ am_mul Q e o n u a

/-- A negative multiplier can reach a count only at zero. -/
theorem bp_even_count (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o n) (ha : rc_count Q e o a)
    (ev : BPEven Q e o n a) : CountDvd Q e o n a := by
  obtain ⟨u,hu,nu⟩ := ev
  rcases hu with h|⟨v,hv,vu⟩
  · exact ⟨u,h,nu⟩
  obtain ⟨t,ht,nv⟩ := cd_mul w hp.1 hv
  have ta := ag_distrib w vu nv nu (am_zero_right w (ad_axis w nu))
  exact cd_zero w hp.1 (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w ha) ta).2

theorem bp_even_neg (w : rw_marked Q e o f M D P)
    (ev : BPEven Q e o n a) (neg : IntrinsicSum Q a b o) : BPEven Q e o n b := by
  obtain ⟨u,hu,nu⟩ := ev
  obtain ⟨v,uv⟩ := (an_group w).reversible.onto u o
  obtain ⟨t,nv,_⟩ := am_total w (ad_axis w nu) v
  have at' := ag_distrib w uv nu nv (am_zero_right w (ad_axis w nu))
  exact ⟨v,whole_neg w hu uv,am_move w nv am_refl am_refl (an_unique w at' neg)⟩

/-- Take the magnitude of the first factor, preserving the multiple
    of n in the product and transporting divisibility back to the factor. -/
theorem bp_even_magnitude (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (ab : am_mul Q e o a b c) (ev : BPEven Q e o n c) :
    ∃ x y, rc_count Q e o x ∧ am_mul Q e o x b y ∧ BPEven Q e o n y ∧
      (CountDvd Q e o n x → BPEven Q e o n a) := by
  rcases ha with h|⟨x,hx,xa⟩
  · refine ⟨a,c,h,ab,ev,?_⟩
    rintro ⟨u,hu,nu⟩
    exact ⟨u,.inl hu,nu⟩
  obtain ⟨y,xb,_⟩ := am_total w (cd_axis w hx) b
  have yc := ad_right w (an_group w) xa xb ab am_zero_left
  refine ⟨x,y,hx,xb,bp_even_neg w ev (an_swap w yc),?_⟩
  rintro ⟨u,hu,nu⟩
  exact bp_even_neg w ⟨u,.inl hu,nu⟩ xa

/-- Apply the prime product test to the two magnitudes, then recover
    the original signs of the factors. -/
theorem bp_even_product (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o n) (ha : Whole Q e o a) (hb : Whole Q e o b)
    (ab : am_mul Q e o a b c) (ev : BPEven Q e o n c) :
    BPEven Q e o n a ∨ BPEven Q e o n b := by
  obtain ⟨x,t,hx,xb,et,left⟩ := bp_even_magnitude w ha ab ev
  have bx := aq_comm w xb (am_star_axis w (whole_real w hb))
  obtain ⟨y,z,hy,yx,ez,right⟩ := bp_even_magnitude w hb bx et
  have nz := bp_even_count w hp (count_mul w hy hx yx) ez
  rcases count_euclid w hp hy hx yx nz with ny|nx
  · exact .inr (right ny)
  exact .inl (left nx)

theorem bp_odd_one (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o n) : ¬ BPEven Q e o n e := by
  intro ev
  obtain ⟨u,hu,nu⟩ := bp_even_count w hp (count_one w) ev
  exact hp.2.2.1 (factor_one w hp.1 hu nu).1

#print axioms BPEven
#print axioms bp_even_count
#print axioms bp_even_neg
#print axioms bp_even_magnitude
#print axioms bp_even_product
#print axioms bp_odd_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
