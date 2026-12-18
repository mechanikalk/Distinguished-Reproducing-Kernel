import RHFactorization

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

variable {F G : X → X → Prop}

/-- The prime count is zero precisely when the prime is absent. -/
theorem order_zero (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : PrimeEquation Q e o i q) (hx : Gaussian Q e o i x) :
    OrderAt Q e o i q x o ↔ ¬ Divides Q e o i q x := by
  refine ⟨?_,order_start hx⟩
  intro v
  rcases order_cases w hi hq v with ⟨_,no⟩|⟨u,m,_,prev,_,step⟩
  · exact no
  exact (roc_live w (order_info w hi hq prev).2 step am_refl).elim

/-- Exact additivity of prime counts for the recovered product and sum. -/
theorem order_mul (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hq : PrimeEquation Q e o i q)
    (ha : OrderAt Q e o i q x a) (hb : OrderAt Q e o i q y b)
    (xy : am_mul Q e o x y z) (ab : IntrinsicSum Q a b c) :
    OrderAt Q e o i q z c := by
  let S (u m : X) := Gaussian Q e o i u ∧ ∀ t r, am_mul Q e o u y t →
    IntrinsicSum Q m b r → OrderAt Q e o i q t r
  suffices S x a from this.2 z c xy ab
  refine ha S ?_ ?_
  · intro u hu no
    refine ⟨hu,?_⟩
    intro t r uy ob
    have rb : r = b := pin (rw_exact pin (am_star_axis w (rc_self w (order_info w hi hq hb).2)))
      (am_rev ((rc_add_zero w am_refl).mp (an_swap w ob)))
    subst r
    exact order_preserved w pin hi hq hu no hb uy
  intro u m v n ih qu mn
  refine ⟨gaussian_mul w hi hq.1 ih.1 qu,?_⟩
  intro t r vy nb
  obtain ⟨s,uy,_⟩ := am_total w (gaussian_axis w ih.1) y
  obtain ⟨_,qs,_⟩ := am_total w (gaussian_axis w hq.1) s
  obtain ⟨k,bm⟩ := (an_group w).reversible.toProbeSum.total b m
  exact order_step (ih.2 s k uy (an_swap w bm))
    (am_move w qs am_refl am_refl (am_rev (am_assoc w qu uy vy qs)))
    ((rc_add_step w mn bm).mp (an_swap w nb))

/-- Cancel the same prime factor from two elements with equal orders. -/
theorem order_cancel (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hq : PrimeEquation Q e o i q)
    (hp : PrimeEquation Q e o i p) (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o)
    (hy : Gaussian Q e o i y) (ny : ¬ SameRow Q y o)
    (px : am_mul Q e o p x u) (py : am_mul Q e o p y v)
    (eq : ∀ n, OrderAt Q e o i q u n ↔ OrderAt Q e o i q v n) :
    ∀ n, OrderAt Q e o i q x n ↔ OrderAt Q e o i q y n := by
  obtain ⟨a,ha⟩ := order_total w pin hi hq hp.1 hp.2.1
  obtain ⟨b,hb⟩ := order_total w pin hi hq hx nx
  obtain ⟨c,hc⟩ := order_total w pin hi hq hy ny
  have g := an_group w
  obtain ⟨s,ab⟩ := g.reversible.toProbeSum.total a b
  obtain ⟨t,ac⟩ := g.reversible.toProbeSum.total a c
  have st := order_unique w pin hi hq ((eq s).mp (order_mul w pin hi hq ha hb px ab))
    (order_mul w pin hi hq ha hc py ac)
  subst t
  have bc : b = c := pin (rw_exact pin (am_star_axis w (rc_self w (order_info w hi hq hc).2)))
    (g.cancel ab ac am_refl)
  subst c
  intro n
  exact ⟨fun h => (order_unique w pin hi hq hb h) ▸ hc,
    fun h => (order_unique w pin hi hq hc h) ▸ hb⟩

/-- Equal counts recover the original point up to one unit. -/
theorem same_orders (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o)
    (hy : Gaussian Q e o i y) (ny : ¬ SameRow Q y o)
    (eq : ∀ q, PrimeEquation Q e o i q → ∀ n, OrderAt Q e o i q x n ↔ OrderAt Q e o i q y n) :
    Associate Q e o i x y := by
  let S (u : X) := ∀ v, Gaussian Q e o i v → (¬ SameRow Q v o) →
    (∀ q, PrimeEquation Q e o i q → ∀ n, OrderAt Q e o i q u n ↔ OrderAt Q e o i q v n) →
    Associate Q e o i u v
  refine prime_induction w pin hi hx nx S ?_ ?_ y hy ny eq
  · intro u hu v hv nv same
    rcases unit_cases w hi hv with unit|no
    · exact associate_trans w hi (associate_back w ((associate_unit w).mpr hu))
        ((associate_unit w).mpr unit)
    obtain ⟨q,hq,d⟩ := prime_factor w pin hi hv nv no
    exact ((order_zero w hi hq hv).mp ((same q hq o).mp
      (order_start hu.1 (prime_misses_unit w hi hq hu))) d).elim
  intro p a u hp ha na ih pa v hv nv same
  rcases divisibility_cases w pin hi hp.1 hv nv with ⟨b,hb,pb⟩|no
  · have nb := fun h => nv ((am_zero w pb).mpr (.inr h))
    obtain ⟨r,hr,ra⟩ := ih b hb nb
      (fun q hq => order_cancel w pin hi hq hp ha na hb nb pa pb (same q hq))
    obtain ⟨_,pr,_⟩ := am_total w (gaussian_axis w hp.1) r
    exact ⟨r,hr,az_exchange w pr (aq_comm w pr (gaussian_axis w hr.1)) ra pa pb⟩
  exact ((order_zero w hi hp (gaussian_mul w hi hp.1 ha pa)).mp
    ((same p hp o).mpr (order_start hv no)) ⟨a,ha,pa⟩).elim

/-- Different orientations and different product expressions are allowed
    on the two sides of this comparison. -/
theorem factor_class (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hj : Turn Q e o j)
    (a : Factorization Q e o i x F) (b : Factorization Q e o j y G) :
    (∀ q n, F q n ↔ G q n) ↔ Associate Q e o i x y := by
  obtain ⟨hx,nx,_⟩ := factor_values w pin hi a
  obtain ⟨hy,ny,_⟩ := factor_values w pin hj b
  constructor
  · intro eq
    refine same_orders w pin hi hx nx (gaussian_change w hj hi hy) ny ?_
    intro q hq n
    have fa := factor_iff_order (q := q) (n := n) w pin hi a
    have fb := factor_iff_order (q := q) (n := n) w pin hj b
    exact ⟨fun h => order_change w hj hi (fb.mp ((eq q n).mp (fa.mpr ⟨hq,h⟩))).2,
      fun h => (fa.mp ((eq q n).mpr (fb.mpr
        ⟨prime_change w hi hj hq,order_change w hi hj h⟩))).2⟩
  intro ass q n
  obtain ⟨v,hv,vy⟩ := associate_back w ass
  obtain ⟨u,hu,ux⟩ := ass
  have fa := factor_iff_order (q := q) (n := n) w pin hi a
  have fb := factor_iff_order (q := q) (n := n) w pin hj b
  constructor
  · intro h
    obtain ⟨hq,ord⟩ := fa.mp h
    exact fb.mpr ⟨prime_change w hi hj hq,order_change w hi hj
      (order_preserved w pin hi hq hu.1 (prime_misses_unit w hi hq hu) ord ux)⟩
  intro h
  obtain ⟨hq,ord⟩ := fb.mp h
  have prime := prime_change w hj hi hq
  exact fa.mpr ⟨prime,order_preserved w pin hi prime hv.1 (prime_misses_unit w hi prime hv)
    (order_change w hj hi ord) vy⟩

/-- Existence, domain, exact counts, product rule and uniqueness up to units. -/
def FactorLaws (Q : X → X → Prop) (e o i : X) : Prop :=
  (∀ z, (∃ A, Factorization Q e o i z A) ↔ Gaussian Q e o i z ∧ ¬ SameRow Q z o) ∧
  (∀ z A, Factorization Q e o i z A → ∀ q, PrimeEquation Q e o i q →
    ∃ n, rc_count Q e o n ∧ A q n ∧ ∀ m, A q m → n = m) ∧
  (∀ q x y z a b c, PrimeEquation Q e o i q → OrderAt Q e o i q x a →
    OrderAt Q e o i q y b → am_mul Q e o x y z → IntrinsicSum Q a b c →
    OrderAt Q e o i q z c) ∧
  ∀ j, Turn Q e o j →
    (∀ z A B, Factorization Q e o i z A → Factorization Q e o j z B → ∀ q n, A q n ↔ B q n) ∧
    (∀ x y A B, Factorization Q e o i x A → Factorization Q e o j y B →
      ((∀ q n, A q n ↔ B q n) ↔ Associate Q e o i x y))

theorem factor_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) : FactorLaws Q e o i := by
  refine ⟨?_,?_,fun _ _ _ _ _ _ _ => order_mul w pin hi,fun j hj =>
    ⟨fun _ _ _ a b _ _ => factor_unique w pin hi hj a b,
     fun _ _ _ _ => factor_class w pin hi hj⟩⟩
  · intro z
    constructor
    · rintro ⟨_,fac⟩
      obtain ⟨hz,nz,_⟩ := factor_values w pin hi fac
      exact ⟨hz,nz⟩
    exact fun h => factor_exists w pin hi h.1 h.2
  intro z A fac q hq
  obtain ⟨_,_,sound,total⟩ := factor_values w pin hi fac
  obtain ⟨n,hn⟩ := total q hq
  have v := (sound q n hn).2
  exact ⟨n,(order_info w hi hq v).2,hn,fun m hm => order_unique w pin hi hq v (sound q m hm).2⟩

#print axioms order_zero
#print axioms order_mul
#print axioms order_cancel
#print axioms same_orders
#print axioms factor_class
#print axioms factor_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
