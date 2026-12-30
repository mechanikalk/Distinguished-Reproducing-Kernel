import RHInterior
import RHImmediate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f i q z n a b u h v g r k : X}

/-- Compare a direct reading with every refinement into two Gaussian
    nonunits. Only the second column's final flux is compared. -/
def RefineFlux (Q : X → X → Prop) (e o i q z : X) : Prop :=
  ∀ x y, Gaussian Q e o i x → Gaussian Q e o i y →
    (¬ LatticeUnit Q e o i x) → (¬ LatticeUnit Q e o i y) →
    am_mul Q e o x y q →
    ∀ n a b u h v g r k, NormAt Q e o q n → NormAt Q e o x a → NormAt Q e o y b →
      NormStep Q e o z n o e u h → NormStep Q e o z a o e v g →
      NormStep Q e o z b v g r k → SameRow Q h k

/-- Starting at (zero,unit), one step has flux one and two steps
    have flux one plus the shift. This holds for every representative. -/
theorem refine_flux_iff (w : rw_marked Q e o f M D₀ P)
    (direct : NormStep Q e o z n o e u h)
    (first : NormStep Q e o z a o e v g)
    (second : NormStep Q e o z b v g r k) :
    SameRow Q h k ↔ SameRow Q z o := by
  obtain ⟨_,_,zo,eh,_,_⟩ := direct
  obtain ⟨_,_,zo',eg,ao,gv⟩ := first
  obtain ⟨_,_,zv,gk,_,_⟩ := second
  have he := (rc_add_zero w ((am_zero w zo).mpr (.inr am_refl))).mp eh
  have ge := (rc_add_zero w ((am_zero w zo').mpr (.inr am_refl))).mp eg
  have vg := (rc_add_zero w ((am_zero w ao).mpr (.inr am_refl))).mp (an_swap w gv)
  have zz := am_congr w zv (am_one_right w (ad_axis w zv)) am_refl
    (am_rev (am_trans ge vg))
  have ek := (ag_rows w (am_rev ge) zz am_refl).mp gk
  have group := an_group w
  constructor
  · intro hk
    exact group.cancel ek (group.reversible.toProbeSum.zero group.origin e).2
      (am_rev (am_trans he hk))
  · intro zero
    exact am_trans (am_rev he) ((rc_add_zero w zero).mp ek)

/-- At a nonzero shift the refinement test holds exactly for prime
    marks. Every actual split into two nonunits would fail the test. -/
theorem odd_refine (w : rw_marked Q e o f M D₀ P) (hi : Turn Q e o i)
    (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o) (nu : ¬ LatticeUnit Q e o i q)
    (rz : Aligned Q e z) (nz : ¬ SameRow Q z o) :
    PrimeEquation Q e o i q ↔ RefineFlux Q e o i q z := by
  constructor
  · intro prime x y hx hy nx ny xy
    have units := ((prime_iff_atom w hi).mp prime).2.2.2 x y hx hy xy
    exact (units.elim nx ny).elim
  · intro test
    refine (prime_iff_atom w hi).mpr ⟨hq,nq,nu,?_⟩
    intro x y hx hy xy
    rcases unit_cases w hi hx with ux|nx
    · exact .inl ux
    rcases unit_cases w hi hy with uy|ny
    · exact .inr uy
    obtain ⟨n,qn,cn⟩ := gaussian_norm w hi hq
    obtain ⟨a,xa,ca⟩ := gaussian_norm w hi hx
    obtain ⟨b,yb,cb⟩ := gaussian_norm w hi hy
    have direct := second_start w rz (am_star_axis w (rc_self w cn))
    have first := second_start w rz (am_star_axis w (rc_self w ca))
    obtain ⟨r,k,second⟩ := norm_step_total w rz (am_star_axis w (rc_self w cb)) e e
    have same := test x y hx hy nx ny xy n a b e e e e r k qn xa yb direct first second
    exact (nz ((refine_flux_iff w direct first second).mp same)).elim

#print axioms RefineFlux
#print axioms refine_flux_iff
#print axioms odd_refine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
