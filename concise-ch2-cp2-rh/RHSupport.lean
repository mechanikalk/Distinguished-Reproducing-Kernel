import RHUnique

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i p x y z : X}

def PrimeSupport (Q : X → X → Prop) (e o i z p : X) : Prop :=
  PrimeEquation Q e o i p ∧ Divides Q e o i p z

/-- The least family containing the empty predicate and closed under adjoining a
    disjoint prime class and replacing a predicate by a pointwise equivalent one. -/
def FinitePrimeClasses (Q : X → X → Prop) (e o i : X) (S : X → Prop) : Prop :=
  ∀ F : (X → Prop) → Prop, F (fun _ => False) →
    (∀ T p, F T → PrimeEquation Q e o i p →
      (∀ q, PrimeEquation Q e o i q → Associate Q e o i q p → ¬ T q) →
      F (fun q => T q ∨ (PrimeEquation Q e o i q ∧ Associate Q e o i q p))) →
    (∀ T U, F T → (∀ q, T q ↔ U q) → F U) → F S

/-- Multiplying by a prime adjoins exactly its class, possibly already present. -/
theorem support_step (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (hx : Gaussian Q e o i x)
    (px : am_mul Q e o p x y) (q : X) :
    PrimeSupport Q e o i y q ↔ PrimeSupport Q e o i x q ∨
      (PrimeEquation Q e o i q ∧ Associate Q e o i q p) := by
  constructor
  · rintro ⟨hq,qy⟩
    rcases prime_divides_product w pin hi hq hp.1 hx px qy with qp|qx
    · exact .inr ⟨hq,(prime_match w hi hq hp).mp qp⟩
    exact .inl ⟨hq,qx⟩
  rintro (⟨hq,qx⟩|⟨hq,qp⟩)
  · exact ⟨hq,divides_trans w hi qx ⟨p,hp.1,aq_comm w px (gaussian_axis w hx)⟩⟩
  exact ⟨hq,divides_trans w hi ((prime_match w hi hq hp).mpr qp) ⟨x,hx,px⟩⟩

theorem finite_prime_support (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hz : Gaussian Q e o i z) (nz : ¬ SameRow Q z o) :
    FinitePrimeClasses Q e o i (PrimeSupport Q e o i z) := by
  intro F empty add respect
  refine prime_induction w pin hi hz nz (fun x => F (PrimeSupport Q e o i x)) ?_ ?_
  · intro u hu
    refine respect (fun _ => False) _ empty ?_
    intro q
    constructor
    · intro h
      exact h.elim
    rintro ⟨hq,qu⟩
    exact prime_misses_unit w hi hq hu qu
  intro p x y hp hx nx ih px
  rcases divisibility_cases w pin hi hp.1 hx nx with dx|absent
  · refine respect _ _ ih ?_
    intro q
    have step := support_step w pin hi hp hx px q
    constructor
    · exact fun h => step.mpr (.inl h)
    intro h
    rcases step.mp h with old|⟨hq,qp⟩
    · exact old
    exact ⟨hq,divides_trans w hi ((prime_match w hi hq hp).mpr qp) dx⟩
  have fresh : ∀ q, PrimeEquation Q e o i q → Associate Q e o i q p →
      ¬ PrimeSupport Q e o i x q := by
    intro q hq qp old
    exact absent (divides_trans w hi ((prime_match w hi hp hq).mpr (associate_back w qp)) old.2)
  exact respect _ _ (add _ p ih hp fresh) (fun q => (support_step w pin hi hp hx px q).symm)

#print axioms support_step
#print axioms finite_prime_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
