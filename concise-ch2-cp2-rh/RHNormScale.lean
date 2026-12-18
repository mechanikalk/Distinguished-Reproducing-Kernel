import RHDoublePass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x d : X}

/-- The norm of any nonzero endpoint is strictly positive. -/
theorem endpoint_positive (w : rw_marked Q e o f M D P) (nx : ¬ SameRow Q x o)
    (xd : NormAt Q e o x d) : ro_positive Q e o d := by
  have nd := fun h => nx ((norm_zero w xd).mp h)
  obtain ⟨_,star,mul⟩ := xd
  exact ⟨rr_norm w star mul,nd⟩

/-- There is a unique positive scale r satisfying r² d = 1. The inverse
    of d is a real square. Taking the magnitude of its real square root
    supplies the positive root without an external order or choice. -/
theorem positive_scale (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (pd : ro_positive Q e o d) :
    ∃ r, ro_positive Q e o r ∧ ∃ m, am_mul Q e o r r m ∧ am_mul Q e o m d e ∧
      ∀ a b, ro_positive Q e o a → am_mul Q e o a a b → am_mul Q e o b d e → a = r := by
  obtain ⟨m,_,nm,_,_,md,_,only⟩ := am_inverse w (am_star_axis w (ro_self w pd.1)) pd.2
  obtain ⟨u,star,sq⟩ := ro_quot w pd.1 (ro_unit w).1 pd.2 md
  have nu := fun h => nm ((am_zero w sq).mpr (.inl h))
  obtain ⟨r,_,pr,rr,_⟩ := normalize w pin (ad_axis w sq) nu (show NormAt Q e o u m from ⟨u,star,sq⟩)
  refine ⟨r,pr,m,rr,md,?_⟩
  intro a b pa aa bd
  have am := am_move w aa am_refl am_refl (only b bd)
  have same := (rr_square_split w am rr).resolve_right
    (fun neg => pa.2 (ro_proper w pa.1 pr.1 neg).1)
  exact pin (rw_exact pin (ad_axis w rr)) same

#print axioms endpoint_positive
#print axioms positive_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
