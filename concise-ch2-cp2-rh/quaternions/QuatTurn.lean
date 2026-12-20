import RHPolarSelection
import RHNorm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b x y z u v t : X}

/-- The contact direction representing the alternating area against x. -/
def QuatJ (Q : X → X → Prop) (e o f x u : X) : Prop :=
  ∀ {k r}, wa Q e f o k x r → ap_value Q e o k u r

theorem quat_j_total (w : rw_marked Q e o f M D P) (x : X) :
    ∃ u, QuatJ Q e o f x u :=
  hs_section_direction w x

theorem quat_j_move (w : rw_marked Q e o f M D P) (xu : QuatJ Q e o f x u)
    (xy : SameRow Q x y) (uv : SameRow Q u v) : QuatJ Q e o f y v := by
  intro k r ky
  exact ap_compat w (xu (wa_compat w ky am_refl (am_rev xy) am_refl)) am_refl uv am_refl

theorem quat_j_congr (w : rw_marked Q e o f M D P) (xu : QuatJ Q e o f x u)
    (yv : QuatJ Q e o f y v) (xy : SameRow Q x y) : SameRow Q u v := by
  intro k
  obtain ⟨r,kx⟩ := wa_total w k x
  have ky := wa_compat w kx am_refl xy am_refl
  have contact := (ap_contact (xu kx)).trans (ap_contact (yv ky)).symm
  exact ⟨fun h => w.1 k v (contact.mp (w.1 u k h)),
    fun h => w.1 k u (contact.mpr (w.1 v k h))⟩

theorem quat_j_add (w : rw_marked Q e o f M D P) (xu : QuatJ Q e o f x u)
    (yv : QuatJ Q e o f y v) (xy : IntrinsicSum Q x y z) (uv : IntrinsicSum Q u v t) :
    QuatJ Q e o f z t := by
  intro k r kz
  obtain ⟨a,kx⟩ := wa_total w k x
  obtain ⟨b,ky⟩ := wa_total w k y
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have cr := wa_unique w (raq_add_two w kx ky xy ab) kz
  exact ap_compat w (ah_add_right w (xu kx) (yv ky) uv ab) am_refl am_refl cr

/-- The same area scales in its second slot, while the contact
    reading takes the adjoint of the scalar in that slot. -/
theorem quat_j_scale (w : rw_marked Q e o f M D P) (xu : QuatJ Q e o f x u)
    (ab : am_star Q e o a b) (ax : am_mul Q e o a x y) (bu : am_mul Q e o b u v) :
    QuatJ Q e o f y v := by
  intro k r ky
  obtain ⟨d,kx⟩ := wa_total w k x
  obtain ⟨l,al,_⟩ := am_total w (ad_axis w ax) d
  have lr := wa_unique w (raq_scale_two w kx ax al) ky
  have ku := xu kx
  exact ap_compat w (ah_right w ku (am_star_rev w ab) bu (ah_reverse w ku.1 al))
    am_refl am_refl lr

theorem quat_j_twice (w : rw_marked Q e o f M D P) (xu : QuatJ Q e o f x u)
    (uv : QuatJ Q e o f u v) : IntrinsicSum Q x v o :=
  hs_section_twice w xu uv

theorem quat_j_mark (w : rw_marked Q e o f M D P) : QuatJ Q e o f f e :=
  fun h => wa_read w h

#print axioms QuatJ
#print axioms quat_j_total
#print axioms quat_j_move
#print axioms quat_j_congr
#print axioms quat_j_add
#print axioms quat_j_scale
#print axioms quat_j_twice
#print axioms quat_j_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
