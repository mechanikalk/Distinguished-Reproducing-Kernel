import RHLevels

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i m n p q r s u v x y : X}
variable {S : X → Prop}

/-- A change of mark for the same image preserves the norm. -/
theorem image_norm (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o)
    (yx : SameImage Q e S y x) (xn : NormAt Q e o x n) : NormAt Q e o y n := by
  obtain ⟨u,hu,ux⟩ := associate_back w ((same_image_iff w pin hi eq hx nx).mp yx)
  obtain ⟨b,yb,_⟩ := gaussian_norm w hi (gaussian_mul w hi hu.1 hx ux)
  have eb := norm_mul w (unit_norm w hi hu) xn ux yb
  obtain ⟨t,yt,m⟩ := yb
  exact ⟨t,yt,am_move w m am_refl am_refl (am_congr w eb am_one_left am_refl am_refl)⟩

/-- The edge norm depends only on the two images. Both presentations give
    the same product after multiplication by the nonzero source norm. -/
theorem edge_norm_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (hq : Gaussian Q e o i q) (nq : ¬ SameRow Q q o)
    (hs : Gaussian Q e o i s) (ns : ¬ SameRow Q s o)
    (uq : SameImage Q e S u q) (vs : SameImage Q e S v s)
    (pq : am_mul Q e o p q s) (ru : am_mul Q e o r u v)
    (pn : NormAt Q e o p n) (rm : NormAt Q e o r m) : n = m := by
  obtain ⟨a,qa,ha⟩ := gaussian_norm w hi hq
  obtain ⟨b,sb,_⟩ := gaussian_norm w hi hs
  have ua := image_norm w pin hi eq hq nq uq qa
  have vb := image_norm w pin hi eq hs ns vs sb
  have na : ¬ SameRow Q a o := fun h => nq ((norm_zero w qa).mp h)
  have ra := am_star_axis w (rc_self w ha)
  have nb := norm_mul w pn qa pq sb
  have mb := norm_mul w rm ua ru vb
  exact pin (rw_exact pin (ad_axis w mb))
    ((am_cancel w na (aq_comm w nb ra) (aq_comm w mb ra)).mpr am_refl)

#print axioms image_norm
#print axioms edge_norm_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
