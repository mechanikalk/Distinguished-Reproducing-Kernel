import RHEventCycle
import RHShellLimit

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
variable {R S T : X → X → Prop}

/-- Two columns agreeing even just on their two labels force equal rows. -/
theorem marker_detect (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {B : X → Prop} (bx : B x) (by' : B y) (xx : K x x i) (yy : K y y j)
    (bound : K x y i → K y x j → CellBound Q e o x y i j i j)
    (eq : Equivalent (fun t z => B t ∧ K t x z) (fun t z => B t ∧ K t y z)) : SameRow Q x y := by
  obtain ⟨a,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have h := bound ((eq _ _).mp ⟨bx,xx⟩).2 ((eq _ _).mpr ⟨by',yy⟩).2
  obtain ⟨_,_,_,_,test⟩ := cell_trace w pin h ij ij
  exact test.mp ⟨o,((an_group w).reversible.toProbeSum.zero (ra_origin w) a).2,ro_zero⟩

/-- A common interior marker of squared radius one half. The anchor is
    a unit vector, so it cannot itself serve as an open-ball label. -/
theorem frame_marker (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : CarriedFrame Q e o f d u v) (r : FrameTurn Q o K u v R) :
    ∃ h a x y, IntrinsicSum Q h h e ∧ ro_positive Q e o h ∧
      am_mul Q e o a u x ∧ R x y ∧ rball Q e o x ∧ rball Q e o y ∧
      ap_value Q e o x x h ∧ ap_value Q e o x y o ∧
      ¬ Equivalent (fun t z => K t x z) (fun t z => K t y z) ∧
      ¬ Equivalent (fun t z => rball Q e o t ∧ L t x z) (fun t z => rball Q e o t ∧ L t y z) := by
  obtain ⟨h,ph,hh,_⟩ := shell_tolerance w (ro_unit w)
  obtain ⟨a,fixed,sq⟩ := ph.1
  obtain ⟨x,ax,_⟩ := am_total w (am_star_axis w fixed) u
  obtain ⟨y,xy⟩ := r.1.total x
  have xx := aq_norm w s.1.2.1 ax fixed sq (am_one_right w (am_star_axis w (ro_self w ph.1)))
  have bx := (hs_ball w ((shell_equations (p:=o) (m:=h) w xx).2.mpr hh)).mpr ph
  have by' := (action_ball w k' l' r.1 xy).mp bx
  obtain ⟨j,uj,vj⟩ := r.2.2
  have jy := (hs_action_linear w k' l' r.1).2.2.2 uj xy ax
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have ju := hs_negate_pair w vj zero (ap_swap w s.1.2.2.2 am_star_zero)
  have ao := am_zero_right w (am_star_axis w fixed)
  have adj := aq_second w (ap_linear w (ap_swap w ju am_star_zero) ax ao) fixed jy ao
  have ne : ¬ SameRow Q x y := fun h => ph.2 (ap_unique w (ap_compat w xx am_refl h am_refl) adj)
  obtain ⟨_,ix,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨_,iy,_⟩ := (compact_entries w k').2.2 y
  obtain ⟨_,jx,_⟩ := (partner_entries w l').2.2 x bx
  obtain ⟨_,jy',_⟩ := (partner_entries w l').2.2 y by'
  refine ⟨h,a,x,y,hh,ph,ax,xy,bx,by',xx,adj,?_,?_⟩
  · intro eq
    apply ne
    apply marker_detect w pin (B:=fun _ => True) True.intro True.intro ix iy (compact_cells w k' ix iy)
    intro t z
    exact ⟨fun h => ⟨h.1,(eq t z).mp h.2⟩,fun h => ⟨h.1,(eq t z).mpr h.2⟩⟩
  exact fun eq => ne (marker_detect w pin (B:=rball Q e o) bx by' jx jy'
    (partner_cells w l' bx by' jx jy') eq)

#print axioms marker_detect
#print axioms frame_marker
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
