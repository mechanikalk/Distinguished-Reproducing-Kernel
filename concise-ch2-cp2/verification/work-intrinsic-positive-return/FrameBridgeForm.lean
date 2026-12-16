import FrameBridgeCalculate

/-! Carry adjunction, both signed forms, and the cubic readings across a relation.
    Cross-type version of NativeStateSymmetryForm. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial)

variable {X Y : Type} {Q : X → X → Prop} {P : Y → Y → Prop} {D : X → Y → Prop}
variable {e f o x y z : X} {g i j u v w : Y}

theorem xfer_via_exists (d : Bridge Q P D) {H : X → Prop} {G : Y → Prop}
    (t : ∀ {x u}, D x u → (H x ↔ G u)) : (∃ x, H x) ↔ ∃ u, G u := by
  constructor
  · rintro ⟨x,v⟩
    obtain ⟨u,h⟩ := d.left x
    exact ⟨u,(t h).mp v⟩
  · rintro ⟨u,v⟩
    obtain ⟨x,h⟩ := d.right u
    exact ⟨x,(t h).mpr v⟩

theorem xfer_via_all (d : Bridge Q P D) {H : X → Prop} {G : Y → Prop}
    (t : ∀ {x u}, D x u → (H x ↔ G u)) : (∀ x, H x) ↔ ∀ u, G u := by
  constructor
  · intro a u
    obtain ⟨x,h⟩ := d.right u
    exact (t h).mp (a x)
  · intro a x
    obtain ⟨u,h⟩ := d.left x
    exact (t h).mpr (a u)

theorem xfer_push_anchor (d : Bridge Q P D) (m : D e g) (h : Anchor Q e) : Anchor P g := by
  obtain ⟨a,b,v,r,l,k⟩ := h
  obtain ⟨u,t⟩ := d.left a
  obtain ⟨w,x,_,z⟩ := d.ray m r
  exact ⟨u,w,(d.origin t).mp v,z,xfer_push_sum d x m t l,(d.edge x m).mp k⟩

variable (p : Spine Q e f o) (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
include p s d m

theorem xfer_star (dx : D x u) (dy : D y v) :
    Projective.star Q e x y ↔ Projective.star P g u v := by
  apply and_congr (xfer_radial p s d m dx)
  apply and_congr (xfer_radial p s d m dy)
  have transfer {a b c r : Prop} (i : a ↔ b) (j : c ↔ r) : (a → c) ↔ (b → r) :=
    ⟨fun h x => j.mp (h (i.mpr x)),fun h x => j.mpr (h (i.mp x))⟩
  have change {a b c r : Prop} (i : a ↔ b) (j : c ↔ r) : (a ↔ c) ↔ (b ↔ r) :=
    ⟨fun h => i.symm.trans (h.trans j),fun h => i.trans (h.trans j.symm)⟩
  refine xfer_via_all d fun dw => transfer (xfer_radial p s d m dw) ?_
  refine change (d.edge dw dx) (xfer_via_exists d fun dc =>
    and_congr (xfer_times p s d m dw dy dc) ?_)
  exact xfer_via_exists d fun dh => and_congr (d.origin dh) (xfer_plus p s d m m dc dh)

theorem xfer_form (sign : Bool) :
    ∀ {x y z u v w}, D x u → D y v → D z w →
      (Projective.form Q e sign x y z ↔ Projective.form P g sign u v w) := by
  intro x y z u v w dx dy dz
  refine xfer_via_exists d fun da => and_congr (xfer_pairing p s d m dx dy da) ?_
  cases sign
  · exact xfer_plus p s d m da dz m
  · exact xfer_plus p s d m m da dz

theorem xfer_cube (dx : D x u) (dy : D y v) : Seed.Cube Q e x y ↔ Seed.Cube P g u v :=
  xfer_via_exists d fun dk => and_congr (xfer_times p s d m dx dx dk)
    (xfer_times p s d m dk dx dy)

#print axioms xfer_via_exists
#print axioms xfer_via_all
#print axioms xfer_push_anchor
#print axioms xfer_star
#print axioms xfer_form
#print axioms xfer_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.FrameBridge
