import RHBareInput
import RHRepeatTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- When the contact level is the unit, the first comparison
    fixes the scale of the second. -/
theorem bare_factor (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) (pair : Contact.Paired Q H G)
    (ux : H u x) (pv : H p v) (uy : Q u y) :
    am_mul Q e o r p v := by
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨c,uc,_⟩ := ap_total w u y
  have ec := ge_touch uc.1 loop ((ap_contact uc).mp uy)
  have h := repeat_paired.mp pair
  have ax := am_of (o:=o) h ea ux
  have ac := am_move w (am_one_right w (ad_axis w ax)) am_refl ec am_refl
  have ar := ap_unique w (ap_linear w uc ax ac) xy
  exact am_move w (am_of h ea pv) ar am_refl am_refl

/-- A contact of the output gives a nonzero multiplier and hence
    a predecessor of x under that very same motion. -/
theorem bare_witness (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) (pz : am_mul Q e o r p z) (zt : Q z t) :
    ∃ H G u v, Contact.Paired Q H G ∧ H u x ∧ H p v ∧ Q u y ∧ Q v t := by
  have nr : ¬ SameRow Q r o :=
    fun h => (am_is_zero w).mpr ((am_zero w pz).mpr (.inl h)) t zt
  rcases pz with ⟨ro,_⟩|⟨H,G,h,er,pz⟩
  · exact (nr ro).elim
  have pair := am_exact w h
  obtain ⟨u,ux⟩ := pair.1.2.1 x
  obtain ⟨a,ua,_⟩ := ap_total w u y
  obtain ⟨b,rb,_⟩ := am_total w xy.1 a
  have br := ap_unique w (ap_linear w ua (am_of pair er ux) rb) xy
  have ae := (am_cancel w nr rb (am_one_right w xy.1)).mpr br
  exact ⟨H,G,u,z,repeat_paired.mpr pair,ux,pz,(ap_contact ua).mpr ((ae e).mpr loop),zt⟩

/-- Reading the whole response needs no chosen scalar label. -/
theorem bare_product (w : rw_marked Q e o f M D P) (loop : Q e e)
    (xy : ap_value Q e o x y r) :
    ContactProduct Q x y p z ↔ am_mul Q e o r p z := by
  constructor
  · intro all
    obtain ⟨a,pa,_⟩ := am_total w xy.1 p
    have za : SameRow Q z a := by
      intro t
      apply (all t).trans
      refine ⟨?_,bare_witness w loop xy pa⟩
      rintro ⟨_,_,_,_,pair,ux,pv,uy,vt⟩
      have va := am_congr w (bare_factor w loop xy pair ux pv uy) pa am_refl am_refl
      exact (va t).mp vt
    exact am_move w pa am_refl am_refl (am_rev za)
  intro pz t
  refine ⟨bare_witness w loop xy pz,?_⟩
  rintro ⟨_,_,_,_,pair,ux,pv,uy,vt⟩
  have vz := am_congr w (bare_factor w loop xy pair ux pv uy) pz am_refl am_refl
  exact (vz t).mp vt

#print axioms bare_factor
#print axioms bare_witness
#print axioms bare_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
