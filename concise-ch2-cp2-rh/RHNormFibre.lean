import RHPrimeStar
import RHWeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i k m n p q r s t x : X}

/-- A prime norm determines a unit class up to conjugation.
    The two classes can coincide. -/
theorem prime_norm_fibre (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pn : NormAt Q e o p n) (qm : NormAt Q e o q m) (pt : am_star Q e o p t) :
    n = m ↔ Associate Q e o i q p ∨ Associate Q e o i q t := by
  have ht := prime_star w hi hp pt
  obtain ⟨_,pu,prod⟩ := id pn
  have ptn := am_move w prod am_refl (am_star_congr w pu pt am_refl) am_refl
  obtain ⟨v,qv,qvm⟩ := id qm
  have hv := gaussian_star w hi hq.1 qv
  constructor
  · intro same
    subst m
    rcases prime_divides_product w pin hi hq hp.1 ht.1 ptn ⟨v,hv,qvm⟩ with left|right
    · exact .inl ((prime_match w hi hq hp).mp left)
    exact .inr ((prime_match w hi hq ht).mp right)
  intro ass
  have eq : ∀ y, Gaussian Q e o i y ↔ Gaussian Q e o i y := fun _ => Iff.rfl
  have qn : NormAt Q e o q n := by
    rcases ass with qp|qt
    · exact image_norm w pin hi eq hp.1 hp.2.1 ((same_image_iff w pin hi eq hp.1 hp.2.1).mpr qp) pn
    have tn : NormAt Q e o t n :=
      ⟨p,am_star_rev w pt,aq_comm w ptn (gaussian_axis w ht.1)⟩
    exact image_norm w pin hi eq ht.1 ht.2.1 ((same_image_iff w pin hi eq ht.1 ht.2.1).mpr qt) tn
  exact pin (rw_exact pin (am_closed w qvm (gaussian_axis w hv))) (norm_unique w qn qm)

/-- The order of a norm adds the counts at a prime and its conjugate,
    including both contributions when they belong to the same class. -/
theorem norm_orders (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (xn : NormAt Q e o x n) (hp : PrimeEquation Q e o i p)
    (pt : am_star Q e o p t) (a : OrderAt Q e o i p x r) (b : OrderAt Q e o i t x s)
    (ab : IntrinsicSum Q r s k) : OrderAt Q e o i p n k := by
  obtain ⟨_,xy,prod⟩ := xn
  exact order_mul w pin hi hp a (order_star w hi b (am_star_rev w pt) xy) prod ab

variable {a b y : X}

/-- Every mark of a given norm has the same grade. Multiplying each
    mark by its conjugate doubles its grade. -/
theorem norm_grade (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (xn : NormAt Q e o x n) (yn : NormAt Q e o y n)
    (gx : Grade Q e o i x a) (gy : Grade Q e o i y b) : a = b := by
  obtain ⟨_,xu,prod⟩ := xn
  obtain ⟨_,yv,prod'⟩ := yn
  obtain ⟨c,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  obtain ⟨d,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have gc := grade_mul w pin hi gx (grade_star w hi gx xu) prod aa
  have gd := grade_mul w pin hi gy (grade_star w hi gy yv) prod' bb
  have same := grade_unique w pin hi gc gd
  subst d
  exact pin (rw_exact pin (am_star_axis w (rc_self w (grade_info w hi gy).2.2)))
    (ri_half_unique w aa bb am_refl)

#print axioms prime_norm_fibre
#print axioms norm_orders
#print axioms norm_grade
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
