import RHEulerData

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

/-- Insert one prime class with arbitrary prescribed multiplicity.
    Every previously inserted class keeps its exact count. -/
theorem insert_power (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o)
    (fresh : ∀ q, PrimeEquation Q e o i q → Associate Q e o i q p → OrderAt Q e o i q x o)
    (hn : rc_count Q e o n) :
    ∃ y, Gaussian Q e o i y ∧ (¬ SameRow Q y o) ∧ ∀ q, PrimeEquation Q e o i q →
      (Associate Q e o i q p → OrderAt Q e o i q y n) ∧
      ((¬ Associate Q e o i q p) → ∀ m, OrderAt Q e o i q x m → OrderAt Q e o i q y m) := by
  refine rc_induct hn (fun a => ∃ y, Gaussian Q e o i y ∧ (¬ SameRow Q y o) ∧
    ∀ q, PrimeEquation Q e o i q →
      (Associate Q e o i q p → OrderAt Q e o i q y a) ∧
      ((¬ Associate Q e o i q p) → ∀ m, OrderAt Q e o i q x m → OrderAt Q e o i q y m)) ?_ ?_
  · intro a ao
    have same : a=o := pin (rw_exact pin (am_null w)) ao
    subst a
    exact ⟨x,hx,nx,fun q hq => ⟨fresh q hq,fun _ _ old => old⟩⟩
  rintro a b _ ⟨y,hy,ny,prev⟩ step
  obtain ⟨z,py,_⟩ := am_total w (gaussian_axis w hp.1) y
  refine ⟨z,gaussian_mul w hi hp.1 hy py,fun eq => ((am_zero w py).mp eq).elim hp.2.1 ny,?_⟩
  intro q hq
  obtain ⟨hit,miss⟩ := prev q hq
  exact ⟨fun qp => order_raise w pin hi hq qp (hit qp) py step,
    fun no m v => order_preserved w pin hi hq hp.1
      (fun div => no ((prime_match w hi hq hp).mp div)) (miss no m v) py⟩

/-- Assemble a denominator by induction on the positive support of a graph
    of counts. No enumeration, ordering of the primes or product is given. -/
theorem euler_realize (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (data : EulerData Q e o i F) :
    ∃ x, Gaussian Q e o i x ∧ (¬ SameRow Q x o) ∧
      ∀ q n, F q n ↔ PrimeEquation Q e o i q ∧ OrderAt Q e o i q x n := by
  obtain ⟨valid,total,unique,transport,support⟩ := data
  let Built (T : X → Prop) := ∃ x, Gaussian Q e o i x ∧ (¬ SameRow Q x o) ∧
    ∀ q, PrimeEquation Q e o i q →
      (T q → ∀ m, F q m → OrderAt Q e o i q x m) ∧ ((¬ T q) → OrderAt Q e o i q x o)
  have empty : Built (fun _ => False) :=
    ⟨e,(unit_one w hi).1,am_one_live w,fun _ hq => ⟨fun h => h.elim,
      fun _ => order_start (unit_one w hi).1 (prime_misses_unit w hi hq (unit_one w hi))⟩⟩
  have add : ∀ T p, Built T → PrimeEquation Q e o i p →
      (∀ q, PrimeEquation Q e o i q → Associate Q e o i q p → ¬ T q) →
      Built (fun q => T q ∨ (PrimeEquation Q e o i q ∧ Associate Q e o i q p)) := by
    rintro T p ⟨x,hx,nx,done⟩ hp fresh
    obtain ⟨n,fn⟩ := total p hp
    obtain ⟨y,hy,ny,ord⟩ := insert_power w pin hi hp hx nx
      (fun q hq qp => (done q hq).2 (fresh q hq qp)) (valid p n fn).2
    refine ⟨y,hy,ny,?_⟩
    intro q hq
    obtain ⟨hit,miss⟩ := ord q hq
    obtain ⟨old,none⟩ := done q hq
    constructor
    · rintro (t|⟨_,qp⟩) m fm
      · exact miss (fun qp => fresh q hq qp t) m (old t m fm)
      have same := unique q n m (transport p q n hp hq qp fn) fm
      exact same ▸ hit qp
    intro absent
    exact miss (fun qp => absent (.inr ⟨hq,qp⟩)) o (none (fun t => absent (.inl t)))
  have respect : ∀ T U, Built T → (∀ q, T q ↔ U q) → Built U := by
    rintro T U ⟨x,hx,nx,done⟩ eq
    exact ⟨x,hx,nx,fun q hq => ⟨fun t => (done q hq).1 ((eq q).mpr t),
      fun no => (done q hq).2 (fun t => no ((eq q).mp t))⟩⟩
  obtain ⟨x,hx,nx,done⟩ := support Built empty add respect
  have sound : ∀ q n, F q n → PrimeEquation Q e o i q ∧ OrderAt Q e o i q x n := by
    intro q n fn
    obtain ⟨hq,hn⟩ := valid q n fn
    refine ⟨hq,?_⟩
    rcases rc_cases hn with no|⟨a,ha,inc⟩
    · have same : n=o := pin (rw_exact pin (am_null w)) no
      subst n
      apply (done q hq).2
      rintro ⟨k,fk,ne⟩
      exact ne ((unique q o k fn fk) ▸ (am_refl : SameRow Q o o))
    exact (done q hq).1 ⟨n,fn,roc_live w ha inc⟩ n fn
  refine ⟨x,hx,nx,fun q n => ⟨sound q n,?_⟩⟩
  rintro ⟨hq,v⟩
  obtain ⟨m,fm⟩ := total q hq
  exact (order_unique w pin hi hq (sound q m fm).2 v) ▸ fm

/-- Match by pointwise logical equivalence. Equality of predicates
    as functions is never required. -/
def Represents (Q : X → X → Prop) (e o i x : X) (F : X → X → Prop) : Prop :=
  Gaussian Q e o i x ∧ (¬ SameRow Q x o) ∧
    ∀ q n, F q n ↔ PrimeEquation Q e o i q ∧ OrderAt Q e o i q x n

theorem euler_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) : EulerData Q e o i F ↔ ∃ x, Represents Q e o i x F := by
  refine ⟨fun data => euler_realize w pin hi data,?_⟩
  rintro ⟨x,hx,nx,graph⟩
  obtain ⟨A,fa⟩ := factor_exists w pin hi hx nx
  have same : ∀ q n, F q n ↔ A q n :=
    fun _ _ => (graph _ _).trans (factor_iff_order w pin hi fa).symm
  obtain ⟨valid,total,unique,transport,support⟩ := factor_euler w pin hi fa
  refine ⟨fun q n v => valid q n ((same q n).mp v),?_,
    fun q m n a b => unique q m n ((same q m).mp a) ((same q n).mp b),
    fun p q n hp hq qp a => (same q n).mpr (transport p q n hp hq qp ((same p n).mp a)),?_⟩
  · intro q hq
    obtain ⟨n,v⟩ := total q hq
    exact ⟨n,(same q n).mpr v⟩
  intro B empty add respect
  refine respect _ _ (support B empty add respect) ?_
  intro q
  constructor
  · rintro ⟨n,v,live⟩
    exact ⟨n,(same q n).mpr v,live⟩
  rintro ⟨n,v,live⟩
  exact ⟨n,(same q n).mp v,live⟩

#print axioms insert_power
#print axioms euler_realize
#print axioms euler_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
