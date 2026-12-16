import SignedOrbitForce
import SignedRayTransport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- A contact somewhere suffices for the negative outside condition.
    Otherwise an action taking e to x would align x with every
    preimage of y under the perpendicular motion. -/
theorem hs_ray_outside (rot : hs_perp_motion Q R)
    (test : hs_interchange Q e) (hit : Q x y) : ¬ ∀ z, Aligned Q e z := by
  intro all
  obtain ⟨j,jy⟩ := rot.1.right y
  rcases test x (all x) with blank|⟨u,v,⟨H,G,h,eu,_⟩,A,B,g,ux,_⟩
  · exact blank y hit
  have ju := (h.1.2.2 eu j).mp (total_aligned_flip (all j))
  exact rot.2 j y jy x (total_aligned_flip ((g.1.2.2 ux j).mp ju)) hit

/-- A contact anywhere on the axis gives a contact at e. -/
theorem hs_ray_at (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (test : hs_interchange Q e) (off : ¬ ∀ z, Aligned Q e z)
    (ex : Aligned Q e x) (al : Aligned Q x y) (hit : Q x y) :
    ∃ k, Aligned Q e k ∧ Q k e := by
  obtain ⟨H,G,h,ex'⟩ := (hs_orbit_axes zero test ex).resolve_left
    (fun ox => zero y ((ox y).mpr hit))
  obtain ⟨k,ek,ek'⟩ := hs_ray_pair (rb_shift_back (hs_orbit_reflect sym zero off test h))
    ex' al hit
  exact ⟨k,ek,sym _ _ ek'⟩

/-- A line contact at a point touching the axis can be brought to e.
    The local symmetry is used only at a point touching e itself. -/
theorem hs_ray_touch (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (test : hs_interchange Q e) (off : ¬ ∀ z, Aligned Q e z)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (et : Aligned Q e t) (xt : Q x t) (al : Aligned Q x y) (hit : Q x y) :
    ∃ k, Aligned Q e k ∧ Q k e := by
  obtain ⟨H,G,h,et'⟩ := (hs_orbit_axes zero test et).resolve_left
    (fun ot => zero x ((ot x).mpr (sym _ _ xt)))
  have p := sc_swap sym (hs_orbit_reflect sym zero off test h)
  obtain ⟨w,wx⟩ := p.1.2.1 x
  obtain ⟨a,V,g,move,ea⟩ := turn w ((p.2.2 wx et').mpr xt)
  obtain ⟨b,wb,wb'⟩ := hs_ray_pair (rb_shift_back p) wx al hit
  obtain ⟨c,ac,ac'⟩ := hs_ray_bridge g move wb wb'
  exact hs_ray_at sym zero test off ea ac ac'

/-- A single contact on any line supplies the axial witness. The
    point named e has no prescribed level. No slide is needed here. -/
theorem hs_ray_locate (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (test : hs_interchange Q e) (al : Aligned Q x y) (hit : Q x y) :
    ∃ k, Aligned Q e k ∧ Q k e := by
  have off := hs_ray_outside rot test hit
  rcases cover x with ⟨t,ft,xt⟩|ex
  · obtain ⟨u,xu⟩ := rot.1.left x
    obtain ⟨v,tv⟩ := rot.1.left t
    obtain ⟨b,ub,ub'⟩ := hs_ray_bridge rot.1 xu al hit
    have ev := (ir_aligned rot.1 fe tv).mp (rw_align ft)
    exact hs_ray_touch sym zero test off turn ev ((rot.1.edge xu tv).mp xt) ub ub'
  exact hs_ray_at sym zero test off ex al hit

/-- A contact on the axis separates the two directions. -/
theorem hs_ray_separate (zero : Origin Q o) (rot : hs_perp_motion Q R)
    (fe : R f e) (test : hs_interchange Q e)
    (ek : Aligned Q e k) (ke : Q k e) : ¬ Aligned Q e f := by
  intro ef
  obtain ⟨H,G,h,ek'⟩ := (hs_orbit_axes zero test ek).resolve_left
    (fun ok => zero e ((ok e).mpr ke))
  have fk := (h.1.2.2 ek' f).mp (total_aligned_flip ef)
  exact rot.2 f e fe k (total_aligned_flip fk) ke

#print axioms hs_ray_outside
#print axioms hs_ray_at
#print axioms hs_ray_touch
#print axioms hs_ray_locate
#print axioms hs_ray_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
