import RHFactors
import RHSearch
import RHGCD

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

/-- Test a proposed divisor using the quotient of that divisor by the
    common generator. Only the target needs to be nonzero. -/
theorem divisibility_cases (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hx : Gaussian Q e o i x) (hz : Gaussian Q e o i z)
    (nz : ¬ SameRow Q z o) : Divides Q e o i x z ∨ ¬ Divides Q e o i x z := by
  obtain ⟨d,g⟩ := euclidean_generator w pin hi hx hz
  obtain ⟨u,hu,du⟩ := g.2.1
  have nd : ¬ SameRow Q d o := by
    obtain ⟨_,_,dv⟩ := g.2.2.1
    exact fun h => nz ((am_zero w dv).mpr (.inl h))
  have test := reverse_factor w nd hu du
  rcases unit_cases w hi hu with yes|no
  · exact .inl (divides_trans w hi (test.mpr yes) g.2.2.1)
  exact .inr (fun xz => no (test.mp (common_greatest w hi g (divides_self w hi hx) xz)))

/-- Exhibit a proper split, or certify the prime equation. No appeal to
    excluded middle for arbitrary existence statements. -/
theorem prime_or_split (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hz : Gaussian Q e o i z) (nz : ¬ SameRow Q z o)
    (nu : ¬ LatticeUnit Q e o i z) :
    PrimeEquation Q e o i z ∨ ∃ x y, Gaussian Q e o i x ∧ Gaussian Q e o i y ∧
      am_mul Q e o x y z ∧ (¬ LatticeUnit Q e o i x) ∧ ¬ LatticeUnit Q e o i y := by
  obtain ⟨n,zn,hn⟩ := gaussian_norm w hi hz
  let Split (x : X) := (¬ LatticeUnit Q e o i x) ∧ ∃ y,
    Gaussian Q e o i y ∧ am_mul Q e o x y z ∧ ¬ LatticeUnit Q e o i y
  have test : ∀ x, Gaussian Q e o i x → Split x ∨ ¬ Split x := by
    intro x hx
    rcases unit_cases w hi hx with unit|nx
    · exact .inr (fun s => s.1 unit)
    rcases divisibility_cases w pin hi hx hz nz with ⟨y,hy,xy⟩|no
    · rcases unit_cases w hi hy with unit|ny
      · right
        rintro ⟨_,v,_,xv,nv⟩
        have live := fun h => nz ((am_zero w xy).mpr (.inl h))
        exact nv (unit_move w unit ((am_cancel w live xy xv).mpr am_refl))
      exact .inl ⟨nx,y,hy,xy,ny⟩
    right
    rintro ⟨_,y,hy,xy,_⟩
    exact no ⟨y,hy,xy⟩
  rcases grid_search w pin hi hn Split test with ⟨x,hx,nx,y,hy,xy,ny⟩|none
  · exact .inr ⟨x,y,hx,hy,xy,nx,ny⟩
  left
  apply (prime_iff_atom w hi).mpr
  refine ⟨hz,nz,nu,?_⟩
  intro x y hx hy xy
  rcases unit_cases w hi hx with unit|nx
  · exact .inl unit
  rcases unit_cases w hi hy with unit|ny
  · exact .inr unit
  obtain ⟨_,xm,_,_,le⟩ := factor_size w hi hx hy nz xy zn ny
  exact (none x (grid_bound w hi hx xm le) ⟨nx,y,hy,xy,ny⟩).elim

theorem prime_factor (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hz : Gaussian Q e o i z) (nz : ¬ SameRow Q z o)
    (nu : ¬ LatticeUnit Q e o i z) :
    ∃ p, PrimeEquation Q e o i p ∧ Divides Q e o i p z := by
  let Goal (n : X) := ∀ x, Gaussian Q e o i x → (¬ SameRow Q x o) →
    (¬ LatticeUnit Q e o i x) → NormAt Q e o x n →
    ∃ p, PrimeEquation Q e o i p ∧ Divides Q e o i p x
  have step : ∀ n, rc_count Q e o n →
      (∀ m, rc_count Q e o m → Smaller Q e o m n → Goal m) → Goal n := by
    intro n _ ih x hx nx ux xn
    rcases prime_or_split w pin hi hx nx ux with prime|⟨a,b,ha,hb,ab,ua,ub⟩
    · exact ⟨x,prime,divides_self w hi hx⟩
    obtain ⟨m,am',hm,lt,_⟩ := factor_size w hi ha hb nx ab xn ub
    have na := fun h => nx ((am_zero w ab).mpr (.inl h))
    obtain ⟨p,hp,pa⟩ := ih m hm lt a ha na ua am'
    exact ⟨p,hp,divides_trans w hi pa ⟨b,hb,ab⟩⟩
  obtain ⟨n,zn,hn⟩ := gaussian_norm w hi hz
  exact count_descent w pin Goal step hn z hz nz nu zn

/-- Induction by adjoining one prime at a time to a unit. -/
theorem prime_induction (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hz : Gaussian Q e o i z) (nz : ¬ SameRow Q z o)
    (S : X → Prop) (start : ∀ u, LatticeUnit Q e o i u → S u)
    (grow : ∀ p x y, PrimeEquation Q e o i p → Gaussian Q e o i x →
      (¬ SameRow Q x o) → S x → am_mul Q e o p x y → S y) : S z := by
  let Goal (n : X) := ∀ y, Gaussian Q e o i y → (¬ SameRow Q y o) → NormAt Q e o y n → S y
  have step : ∀ n, rc_count Q e o n →
      (∀ m, rc_count Q e o m → Smaller Q e o m n → Goal m) → Goal n := by
    intro n _ ih y hy ny yn
    rcases unit_cases w hi hy with u|nu
    · exact start y u
    obtain ⟨p,hp,x,hx,px⟩ := prime_factor w pin hi hy ny nu
    have nx := fun h => ny ((am_zero w px).mpr (.inr h))
    obtain ⟨m,xm,hm,lt,_⟩ := factor_size w hi hx hp.1 ny
      (aq_comm w px (gaussian_axis w hx)) yn ((prime_iff_atom w hi).mp hp).2.2.1
    exact grow p x y hp hx nx (ih m hm lt x hx nx xm) px
  obtain ⟨n,zn,hn⟩ := gaussian_norm w hi hz
  exact count_descent w pin Goal step hn z hz nz zn

#print axioms divisibility_cases
#print axioms prime_or_split
#print axioms prime_factor
#print axioms prime_induction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
