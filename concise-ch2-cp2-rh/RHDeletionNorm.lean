import RHDeletion
import RHDefectPair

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

variable {K L : X → X → X → Prop} {g h : X}

/-- At the split uv=n the coefficient of the missing multiples has
    reciprocal u. The multiplier therefore satisfies m u = p. -/
theorem deletion_product (w : rw_marked Q e o f M D P)
    (live : ¬ SameRow Q a o) (rd : Aligned Q e d) (ud : am_mul Q e o u d a)
    (pd : am_mul Q e o p d t) (ma : am_mul Q e o m a t) :
    am_mul Q e o m u p := by
  have nd := fun z => live ((am_zero w ud).mpr (.inr z))
  obtain ⟨l,mu,_⟩ := am_total w (ad_axis w ma) u
  obtain ⟨v,ld,_⟩ := am_total w (am_closed w mu (ad_axis w ud)) d
  have vt := am_assoc w mu ud ld ma
  have lp := (am_cancel w nd (aq_comm w ld rd) (aq_comm w pd rd)).mpr vt
  exact am_move w mu am_refl am_refl lp

/-- If m u = p and u v = N(p), unit norm of m is exactly
    conjugacy of the two local roots. -/
theorem quotient_norm (w : rw_marked Q e o f M D P)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n)
    (mu : am_mul Q e o m u p) (uv : am_mul Q e o u v n) :
    NormAt Q e o m e ↔ am_star Q e o u v := by
  have nu := fun z => np ((am_zero w mu).mpr (.inr z))
  constructor
  · intro unit
    obtain ⟨d,r,ur,ud⟩ := scalar_norm w (ad_axis w uv)
    have ed := norm_mul w unit ⟨r,ur,ud⟩ mu pn
    have dn := am_congr w am_one_left ed am_refl am_refl
    exact am_star_move w ur am_refl ((am_cancel w nu ud uv).mpr dn)
  intro star
  obtain ⟨l,r,mr,ml⟩ := scalar_norm w (ad_axis w mu)
  have ln := norm_mul w ⟨r,mr,ml⟩ ⟨v,star,uv⟩ mu pn
  have rn := (norm_pair_axis w pn).1
  have nn := fun z => np ((norm_zero w pn).mp z)
  have le := (am_cancel w nn (aq_comm w ln rn) (am_one_right w rn)).mpr am_refl
  exact ⟨r,mr,am_move w ml am_refl am_refl le⟩

/-- Exact reproduction of all labels by this deletion action is
    equivalent to the exchanged branch of the local split. -/
theorem deletion_conjugate (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n)
    (ra : Aligned Q e a) (live : ¬ SameRow Q a o) (rb : Aligned Q e b)
    (bd : IntrinsicSum Q b d a) (ud : am_mul Q e o u d a) (uv : am_mul Q e o u v n) :
    hs_central K (DeletionAction Q e o p a b) ↔ am_star Q e o u v := by
  have rd := az_diff_axis w rb ra bd
  obtain ⟨_,sp,_⟩ := id pn
  obtain ⟨_,pd,_⟩ := am_total w (am_star_axis w sp) d
  obtain ⟨_,ma⟩ := ap_divide w ra (am_closed w pd rd) live
  have eq := (deletion_return w k' l' ra live bd pd ma).2.2.1
  exact eq.symm.trans (quotient_norm w np pn (deletion_product w live rd ud pd ma) uv)

#print axioms deletion_product
#print axioms quotient_norm
#print axioms deletion_conjugate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
