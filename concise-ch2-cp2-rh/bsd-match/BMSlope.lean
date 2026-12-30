import BGPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c i m n p q r x R T U : X}
variable {K L : X → X → X → Prop}

/-- Away from the anchor the prime trace equals the distance
    multiplied by the square of the slope through the anchor. -/
theorem bm_slope (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c)
    (pt : BJPoint Q e o c x U) (xr : IntrinsicSum Q x n r) (nr : ¬ SameRow Q r o)
    (mr : am_mul Q e o m r U) (mm : am_mul Q e o m m R)
    (read : BPTrace Q e o K L i p x T) : am_mul Q e o r R T := by
  obtain ⟨_,rt,uu⟩ := bp_weight w kc lc hi hp pn en curve pt.1 pt.2.2 xr read
  have ar := ad_axis w rt
  have rm := aq_comm w mr ar
  obtain ⟨_,rr,_⟩ := am_total w ar r
  obtain ⟨B,rR,_⟩ := am_total w ar R
  obtain ⟨_,rB,_⟩ := am_total w ar B
  have prod := aq_quad w rm rm rr mm uu
  have eq := (am_cancel w nr rt rB).mpr (am_assoc w rr rR prod rB)
  exact am_move w rR am_refl am_refl (am_rev eq)

#print axioms bm_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
