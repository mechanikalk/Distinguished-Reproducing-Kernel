import RHLevels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f i p q b x y : X}
variable {S : X → Prop}

/-- A prime step reaching a product of two primes matches one
    factor. Cancellation determines the class of its starting mark. -/
theorem prime_parent_factor (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (hq : Gaussian Q e o i q)
    (pq : am_mul Q e o p q b) (hx : PrimeEquation Q e o i x)
    (hy : PrimeEquation Q e o i y) (xy : am_mul Q e o x y b) :
    (Associate Q e o i p x ∧ Associate Q e o i q y) ∨
    (Associate Q e o i p y ∧ Associate Q e o i q x) := by
  have nb : ¬ SameRow Q b o := fun h => ((am_zero w xy).mp h).elim hx.2.1 hy.2.1
  rcases prime_divides_product w pin hi hp hx.1 hy.1 xy ⟨q,hq,pq⟩ with left|right
  · have px := (prime_match w hi hp hx).mp left
    exact .inl ⟨px,(cofactor_class w nb hy.1 hq xy pq).mp px⟩
  have py := (prime_match w hi hp hy).mp right
  have yx := aq_comm w xy (gaussian_axis w hy.1)
  exact .inr ⟨py,(cofactor_class w nb hx.1 hq yx pq).mp py⟩

/-- The endpoint determines the unordered pair of unit classes,
    including the case of a repeated prime. -/
theorem prime_parents_norm (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pq : am_mul Q e o p q b) (hx : PrimeEquation Q e o i x)
    (hy : PrimeEquation Q e o i y) (xy : am_mul Q e o x y b) :
    (Associate Q e o i p x ∧ Associate Q e o i q y) ∨
    (Associate Q e o i p y ∧ Associate Q e o i q x) :=
  prime_parent_factor w pin hi hp hq.1 pq hx hy xy

/-- The immediate predecessor images of the composite are exactly
    the images of its two prime factors. Every representative of
    either image occurs, even when both images coincide. -/
theorem prime_parents (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (pq : am_mul Q e o p q b) (x : X) :
    (S x ∧ CoverStep Q e S x b) ↔ SameImage Q e S x p ∨ SameImage Q e S x q := by
  have xp := same_image_iff (y := x) w pin hi eq hp.1 hp.2.1
  have xq := same_image_iff (y := x) w pin hi eq hq.1 hq.2.1
  constructor
  · rintro ⟨sx,A,B,C,E,ab,ex,ce,eb,cover⟩
    obtain ⟨r,hr,rx⟩ := (image_cover w pin hi eq ab ex ce eb).mp cover
    rcases prime_parent_factor w pin hi hr ((eq x).mp sx) rx hp hq pq with a|a
    · exact .inr (xq.mpr a.2)
    exact .inl (xp.mpr a.2)
  have nb : ¬ SameRow Q b o := fun h => ((am_zero w pq).mp h).elim hp.2.1 hq.2.1
  have step : (Gaussian Q e o i x ∧ ∃ r, PrimeEquation Q e o i r ∧ am_mul Q e o r x b) →
      S x ∧ CoverStep Q e S x b := by
    rintro ⟨hx,r,hr,rx⟩
    have nx := fun h => nb ((am_zero w rx).mpr (.inr h))
    exact ⟨(eq x).mpr hx,(cover_iff w pin hi eq hx nx).mpr ⟨r,hr,rx⟩⟩
  rintro (a|a)
  · obtain ⟨hx,r,hr,rx⟩ := parent_transport w hi hq hp.1
      (aq_comm w pq (gaussian_axis w hq.1)) (xp.mp a)
    exact step ⟨hx,r,hr.1,rx⟩
  obtain ⟨hx,r,hr,rx⟩ := parent_transport w hi hp hq.1 pq (xq.mp a)
  exact step ⟨hx,r,hr.1,rx⟩

#print axioms prime_parent_factor
#print axioms prime_parents_norm
#print axioms prime_parents
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
