import RHLevels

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

/-- One count for each prime class. Only finitely many classes have
    nonzero count. The relation uses all prime names, so no choice of
    a representative is involved. -/
def EulerData (Q : X → X → Prop) (e o i : X) (F : X → X → Prop) : Prop :=
  (∀ q n, F q n → PrimeEquation Q e o i q ∧ rc_count Q e o n) ∧
  (∀ q, PrimeEquation Q e o i q → ∃ n, F q n) ∧
  (∀ q m n, F q m → F q n → m = n) ∧
  (∀ p q n, PrimeEquation Q e o i p → PrimeEquation Q e o i q →
    Associate Q e o i q p → F p n → F q n) ∧
  FinitePrimeClasses Q e o i (fun q => ∃ n, F q n ∧ ¬ SameRow Q n o)

/-- A change of representative leaves each prime-removal count unchanged.
    At the base, divisibility by q would give divisibility by p. Each
    subsequent factor p raises the order at q by one. -/
theorem order_associate (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (hq : PrimeEquation Q e o i q)
    (qp : Associate Q e o i q p) (v : OrderAt Q e o i p z n) :
    OrderAt Q e o i q z n := by
  have pq := (prime_match w hi hp hq).mpr (associate_back w qp)
  exact v (OrderAt Q e o i q)
    (fun _ hx no => order_start hx (fun d => no (divides_trans w hi pq d)))
    (fun _ _ _ _ => order_raise w pin hi hq qp)

/-- The prime occurs precisely when its count lies off the origin row. -/
theorem order_divides (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hq : PrimeEquation Q e o i q) (v : OrderAt Q e o i q z n) :
    Divides Q e o i q z ↔ ¬ SameRow Q n o := by
  rcases order_cases w hi hq v with ⟨rfl,no⟩|⟨x,m,hx,prev,qx,inc⟩
  · exact ⟨fun d => (no d).elim,fun nz => (nz am_refl).elim⟩
  exact ⟨fun _ => roc_live w (order_info w hi hq prev).2 inc,fun _ => ⟨x,hx,qx⟩⟩

theorem factor_euler (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (fac : Factorization Q e o i z F) :
    EulerData Q e o i F := by
  obtain ⟨hz,nz,sound,total⟩ := factor_values w pin hi fac
  refine ⟨?_,total,?_,?_,?_⟩
  · intro q n h
    obtain ⟨hq,v⟩ := sound q n h
    exact ⟨hq,(order_info w hi hq v).2⟩
  · intro q m n a b
    obtain ⟨hq,v⟩ := sound q m a
    exact order_unique w pin hi hq v (sound q n b).2
  · intro p q n hp hq qp a
    exact (factor_iff_order w pin hi fac).mpr
      ⟨hq,order_associate w pin hi hp hq qp (sound p n a).2⟩
  intro C empty add respect
  refine respect _ _ (finite_prime_support w pin hi hz nz C empty add respect) ?_
  intro q
  constructor
  · rintro ⟨hq,d⟩
    obtain ⟨n,h⟩ := total q hq
    exact ⟨n,h,(order_divides w hi hq (sound q n h).2).mp d⟩
  rintro ⟨n,h,live⟩
  obtain ⟨hq,v⟩ := sound q n h
  exact ⟨hq,(order_divides w hi hq v).mpr live⟩

#print axioms EulerData
#print axioms order_associate
#print axioms order_divides
#print axioms factor_euler
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
