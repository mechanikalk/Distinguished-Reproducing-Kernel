import RHComposite

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f i p q b n : X}
variable {S : X → Prop} {K L : X → X → X → Prop}

/-- Read the factor carrying the reciprocal ratio to the adjoint ratio
    at an immediate inclusion of images. -/
def ReadingEdge (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (q b n : X) : Prop :=
  ∃ t r, CellStep Q e o S K L q b t r ∧ am_mul Q e o n r t

/-- A prime step from a nonzero lattice mark realizes its norm
    through the two ratios of the same four cells. -/
theorem edge_of_prime (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hp : PrimeEquation Q e o i p) (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (pq : am_mul Q e o p q b) (pn : NormAt Q e o p n) :
    ReadingEdge Q e o S K L q b n := by
  have cover := (cover_iff w pin hi eq hq nq).mpr ⟨p,hp,pq⟩
  obtain ⟨t,r,edge⟩ := cell_step w pin hi eq k' l' ((eq q).mpr hq) cover
  obtain ⟨a,_,aq,at',ar⟩ := cell_multipliers w pin hi eq k' l' edge
  have rq := gaussian_axis w hq
  have same : a = p := pin (rw_exact pin (ad_axis w pq))
    ((am_cancel w nq (aq_comm w aq rq) (aq_comm w pq rq)).mpr am_refl)
  subst a
  obtain ⟨_,tb,_⟩ := am_total w (am_star_axis w (am_star_rev w at')) b
  exact ⟨t,r,edge,(prime_returns w hi hp hq nq pq at' ar pn tb).2.2.1⟩

/-- Multiply the ratio equation by the recovered prime. Its product
    with the reciprocal is the unit, leaving its norm as the reading. -/
theorem prime_of_edge (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (edge : ReadingEdge Q e o S K L q b n) :
    ∃ p, PrimeEquation Q e o i p ∧ am_mul Q e o p q b ∧ NormAt Q e o p n := by
  obtain ⟨t,_,cells,nr⟩ := edge
  obtain ⟨p,hp,pq,pt,pr⟩ := cell_multipliers w pin hi eq k' l' cells
  have tp := am_compose w nr (am_reverse w pr) (am_one_right w (ad_axis w nr))
  exact ⟨p,hp,pq,t,pt,aq_comm w tp (ad_axis w pr)⟩

#print axioms edge_of_prime
#print axioms prime_of_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
