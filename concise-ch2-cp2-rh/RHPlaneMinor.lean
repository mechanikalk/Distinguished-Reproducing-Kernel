import RHSignedMinor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d g h i j k l m n r s t u v z : X}
variable {sign : Bool} {a' b' d' m' n' : X}

/-- The difference z of the two products survives on both faces.
    Only the contribution from the difference d of the sums changes sign. -/
theorem plane_minor (w : rw_marked Q e o f M D P)
    (rn : Aligned Q e n) (rm : Aligned Q e m) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (nm : am_mul Q e o n m g) (ab : am_mul Q e o a b h) (area : IntrinsicSum Q h z g)
    (sum : IntrinsicSum Q n m u) (cross : IntrinsicSum Q a b v) (gap : IntrinsicSum Q v d u)
    (nn : hs_sign Q o sign n n') (mm : hs_sign Q o sign m m')
    (aa : hs_sign Q o sign a a') (bb : hs_sign Q o sign b b') (dd : hs_sign Q o sign d d')
    (en : IntrinsicSum Q e n' i) (em : IntrinsicSum Q e m' j)
    (ea : IntrinsicSum Q e a' k) (eb : IntrinsicSum Q e b' l)
    (ij : am_mul Q e o i j r) (kl : am_mul Q e o k l s)
    (offset : IntrinsicSum Q z d' t) : IntrinsicSum Q s t r := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,eg⟩ := total e g
  obtain ⟨_,eh⟩ := total e h
  obtain ⟨_,sum',su⟩ := hp_sign_sum w nn mm sum
  obtain ⟨_,cross',sv⟩ := hp_sign_sum w aa bb cross
  obtain ⟨_,gap',sg⟩ := hp_sign_sum w (hs_reverse_sign w sv) dd gap
  have same := hs_sign_unique w (hs_reverse_sign w sg) (hs_reverse_sign w su) am_refl
  have diag := minor_expand w (signed_product_cancel w rn rm nm nn mm) sum' en em ij eg
  have off := minor_expand w (signed_product_cancel w ra rb ab aa bb) cross' ea eb kl eh
  exact raq_medial w (defect_assoc w eh area eg)
    ((ag_rows w am_refl am_refl same).mp gap') off offset diag

/-- Subtracting the two minors doubles the distance term. Adding them
    doubles the area term. These identities require no division. -/
theorem two_minors (w : rw_marked Q e o f M D P)
    (plus : IntrinsicSum Q z d a) (neg : IntrinsicSum Q d u o)
    (minus : IntrinsicSum Q z u b) (dd : IntrinsicSum Q d d i)
    (zz : IntrinsicSum Q z z j) : IntrinsicSum Q b i a ∧ IntrinsicSum Q a b j := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨az_rotate w (ro_back w minus (an_swap w neg)) dd plus,
    raq_medial w zz neg plus minus (zero j).2⟩

#print axioms plane_minor
#print axioms two_minors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
