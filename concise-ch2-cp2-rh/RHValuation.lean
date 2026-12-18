import RHSplit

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

/-- Remove copies of q until it no longer divides the remainder. The
    exponent is a point reached by unit steps, starting at the origin. -/
def OrderAt (Q : X → X → Prop) (e o i q z n : X) : Prop :=
  ∀ S : X → X → Prop,
    (∀ x, Gaussian Q e o i x → (¬ Divides Q e o i q x) → S x o) →
    (∀ x m y r, S x m → am_mul Q e o q x y → IntrinsicSum Q m e r → S y r) →
    S z n

theorem order_start (hx : Gaussian Q e o i x) (no : ¬ Divides Q e o i q x) :
    OrderAt Q e o i q x o := fun _ base _ => base x hx no

theorem order_step (h : OrderAt Q e o i q x m) (qx : am_mul Q e o q x y)
    (inc : IntrinsicSum Q m e n) : OrderAt Q e o i q y n :=
  fun S base step => step x m y n (h S base step) qx inc

theorem order_info (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : PrimeEquation Q e o i q) (h : OrderAt Q e o i q z n) :
    Gaussian Q e o i z ∧ rc_count Q e o n :=
  h (fun x m => Gaussian Q e o i x ∧ rc_count Q e o m)
    (fun _ hx _ => ⟨hx,rc_null am_refl⟩)
    (fun _ _ _ _ ih qx inc => ⟨gaussian_mul w hi hq.1 ih.1 qx,rc_succ ih.2 inc⟩)

theorem order_cases (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : PrimeEquation Q e o i q) (h : OrderAt Q e o i q z n) :
    (n = o ∧ ¬ Divides Q e o i q z) ∨ ∃ x m, Gaussian Q e o i x ∧
      OrderAt Q e o i q x m ∧ am_mul Q e o q x z ∧ IntrinsicSum Q m e n := by
  let Cases (y r : X) := (r = o ∧ ¬ Divides Q e o i q y) ∨ ∃ x m, Gaussian Q e o i x ∧
    OrderAt Q e o i q x m ∧ am_mul Q e o q x y ∧ IntrinsicSum Q m e r
  exact (h (fun y r => OrderAt Q e o i q y r ∧ Cases y r)
    (fun _ hx no => ⟨order_start hx no,.inl ⟨rfl,no⟩⟩)
    (fun x m _ _ ih qx inc => ⟨order_step ih.1 qx inc,
      .inr ⟨x,m,(order_info w hi hq ih.1).1,ih.1,qx,inc⟩⟩)).2

theorem order_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hq : PrimeEquation Q e o i q)
    (h : OrderAt Q e o i q z m) (k : OrderAt Q e o i q z n) : m = n := by
  let S (x a : X) := Gaussian Q e o i x ∧ ∀ b, OrderAt Q e o i q x b → a = b
  suffices S z m from this.2 n k
  refine h S ?_ ?_
  · refine fun x hx no => ⟨hx,?_⟩
    intro b other
    rcases order_cases w hi hq other with ⟨eq,_⟩|⟨u,_,hu,_,qu,_⟩
    · exact eq.symm
    exact (no ⟨u,hu,qu⟩).elim
  intro x a y r ih qx inc
  refine ⟨gaussian_mul w hi hq.1 ih.1 qx,?_⟩
  intro b other
  rcases order_cases w hi hq other with ⟨_,no⟩|⟨u,v,hu,prev,qu,step⟩
  · exact (no ⟨x,ih.1,qx⟩).elim
  have eq : x = u := pin (rw_exact pin (gaussian_axis w hu))
    ((am_cancel w hq.2.1 qx qu).mpr am_refl)
  subst u
  have ev := ih.2 v prev
  subst v
  exact pin (rw_exact pin (am_star_axis w (rc_self w (order_info w hi hq other).2)))
    ((an_group w).single inc step)

theorem prime_misses_unit (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : PrimeEquation Q e o i q) (hu : LatticeUnit Q e o i u) :
    ¬ Divides Q e o i q u := by
  rintro ⟨x,hx,qx⟩
  exact ((prime_iff_atom w hi).mp hq).2.2.1 (product_unit w hi hq.1 hx qx hu).1

theorem prime_match (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : PrimeEquation Q e o i q) (hp : PrimeEquation Q e o i p) :
    Divides Q e o i q p ↔ Associate Q e o i q p := by
  constructor
  · rintro ⟨u,hu,qu⟩
    rcases ((prime_iff_atom w hi).mp hp).2.2.2 q u hq.1 hu qu with unit|unit
    · exact (((prime_iff_atom w hi).mp hq).2.2.1 unit).elim
    exact ⟨u,unit,aq_comm w qu (gaussian_axis w hu)⟩
  rintro ⟨u,hu,uq⟩
  exact ⟨u,hu.1,aq_comm w uq (gaussian_axis w hq.1)⟩

/-- Multiplication by anything prime to q preserves its exact count. -/
theorem order_preserved (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hq : PrimeEquation Q e o i q)
    (hp : Gaussian Q e o i p) (no : ¬ Divides Q e o i q p)
    (h : OrderAt Q e o i q x n) (px : am_mul Q e o p x z) :
    OrderAt Q e o i q z n := by
  let S (u m : X) := Gaussian Q e o i u ∧
    ∀ v, am_mul Q e o p u v → OrderAt Q e o i q v m
  suffices S x n from this.2 z px
  refine h S ?_ ?_
  · intro u hu miss
    refine ⟨hu,fun v pv => order_start (gaussian_mul w hi hp hu pv) ?_⟩
    intro qv
    exact (prime_divides_product w pin hi hq hp hu pv qv).elim no miss
  intro u m y r ih qu inc
  refine ⟨gaussian_mul w hi hq.1 ih.1 qu,?_⟩
  intro v py
  obtain ⟨t,pu,_⟩ := am_total w (gaussian_axis w hp) u
  obtain ⟨_,pq,_⟩ := am_total w (gaussian_axis w hp) q
  exact order_step (ih.2 t pu) (az_exchange w pq (aq_comm w pq (gaussian_axis w hq.1))
    qu pu py) inc

theorem order_raise (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hq : PrimeEquation Q e o i q)
    (qp : Associate Q e o i q p) (h : OrderAt Q e o i q x m)
    (px : am_mul Q e o p x z) (inc : IntrinsicSum Q m e n) :
    OrderAt Q e o i q z n := by
  obtain ⟨u,hu,uq⟩ := qp
  obtain ⟨t,ux,_⟩ := am_total w (gaussian_axis w hu.1) x
  obtain ⟨_,qt,_⟩ := am_total w (gaussian_axis w hq.1) t
  have qu := aq_comm w uq (gaussian_axis w hq.1)
  exact order_step (order_preserved w pin hi hq hu.1 (prime_misses_unit w hi hq hu) h ux)
    (am_move w qt am_refl am_refl (am_rev (am_assoc w qu ux px qt))) inc

#print axioms order_start
#print axioms order_step
#print axioms order_info
#print axioms order_cases
#print axioms order_unique
#print axioms prime_misses_unit
#print axioms prime_match
#print axioms order_preserved
#print axioms order_raise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
