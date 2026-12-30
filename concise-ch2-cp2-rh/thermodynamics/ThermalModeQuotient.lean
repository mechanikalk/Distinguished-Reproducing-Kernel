import ThermalEndpointTrial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- The ratio of two measured diagonals is a shell. When the
    quadrance of one is c times that of the other, its two
    readings recover the hot and cold radii at a common step h.
    The calculation includes c = 0. -/
theorem thermal_mode_quotient (w : rw_marked Q e o f M D P)
    (pp : ro_positive Q e o p) (pd : ro_positive Q e o d)
    (tc : am_mul Q e o T c S) (td : am_mul Q e o T d h)
    (cd : IntrinsicSum Q c d e) (ca : am_mul Q e o c a b)
    (at' : IntrinsicSum Q a t e) (bu : IntrinsicSum Q b u e)
    (xt : am_mul Q e o x t e) (yu : am_mul Q e o y u e)
    (xa : am_mul Q e o x a p) (yb : am_mul Q e o y b i)
    (ep : IntrinsicSum Q e p x) (ei : IntrinsicSum Q e i y) :
    ∃ F q r l v, am_mul Q e o F y x ∧ RadialCell Q e o F q r ∧
      ro_positive Q e o q ∧ ro_positive Q e o r ∧
      am_mul Q e o S q l ∧ am_mul Q e o h i l ∧
      am_mul Q e o T r v ∧ am_mul Q e o h p v := by
  obtain ⟨r,F,_,_,dr,er,_,fy,_⟩ :=
    thermal_transport_spread w cd ca at' bu xt yu xa ep ei
  have pr := ro_times w pd pp dr
  have pf := ro_rise w (ro_unit w).1 pr er
  obtain ⟨z,_,fz,_⟩ := thermal_divide w pf (ro_unit w)
  obtain ⟨q,zq⟩ := (an_group w).reversible.onto z e
  have cell := (thermal_cell_iff w).mpr ⟨er,pr.1,z,fz,an_swap w zq⟩
  obtain ⟨_,nq,_,_,fq,_⟩ := thermal_cell_read w cell
  have pq : ro_positive Q e o q := ⟨nq,fun qo => pr.2 ((am_zero w fq).mpr (.inr qo))⟩
  obtain ⟨m,cp,_⟩ := am_total w (ad_axis w ca) p
  have fi := thermal_reassociate w fy yb (raq_cross w ca xa cp)
  obtain ⟨k,cq,_⟩ := am_total w (ad_axis w ca) q
  obtain ⟨j,di,_⟩ := am_total w (ad_axis w dr) i
  obtain ⟨n,cr,_⟩ := am_total w (ad_axis w ca) r
  have fk := raq_cross w cq fq cr
  have fj := raq_cross w di fi (raq_cross w cp dr cr)
  have dk := am_move w di am_refl am_refl ((am_cancel w pf.2 fj fk).mpr am_refl)
  obtain ⟨l,sq,_⟩ := am_total w (am_closed w tc (ad_axis w ca)) q
  obtain ⟨v,tr,_⟩ := am_total w (ad_axis w td) r
  exact ⟨F,q,r,l,v,fy,cell,pq,pr,sq,
    am_compose w td dk (thermal_reassociate w tc cq sq),tr,am_compose w td dr tr⟩

#print axioms thermal_mode_quotient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
