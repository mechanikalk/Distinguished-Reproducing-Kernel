import NativeStateSymmetryCalculate

/-! Existential witnesses travel with the relation and require no choice functions. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem via_exists (d : Bridge Q P D) {H G : X → Prop}
    (t : ∀ {x u}, D x u → (H x ↔ G u)) : (∃ x, H x) ↔ ∃ u, G u := by
  constructor
  · rintro ⟨x,v⟩
    obtain ⟨u,h⟩ := d.left x
    exact ⟨u,(t h).mp v⟩
  · rintro ⟨u,v⟩
    obtain ⟨x,h⟩ := d.right u
    exact ⟨x,(t h).mpr v⟩

theorem via_all (d : Bridge Q P D) {H G : X → Prop}
    (t : ∀ {x u}, D x u → (H x ↔ G u)) : (∀ x, H x) ↔ ∀ u, G u := by
  constructor
  · intro a u
    obtain ⟨x,h⟩ := d.right u
    exact (t h).mp (a x)
  · intro a x
    obtain ⟨u,h⟩ := d.left x
    exact (t h).mpr (a u)

theorem push_anchor (d : Bridge Q P D) (m : D e g) (h : Anchor Q e) : Anchor P g := by
  obtain ⟨a,b,v,r,l,k⟩ := h
  obtain ⟨u,t⟩ := d.left a
  obtain ⟨w,x,_,z⟩ := d.ray m r
  exact ⟨u,w,(d.origin t).mp v,z,push_sum d x m t l,(d.edge x m).mp k⟩

variable (p : Spine Q e f o) (s : Spine P g i j) (d : Bridge Q P D) (m : D e g)
include p s d m

theorem carry_star (dx : D x u) (dy : D y v) :
    Projective.star Q e x y ↔ Projective.star P g u v := by
  apply and_congr (carry_radial p s d m dx)
  apply and_congr (carry_radial p s d m dy)
  have transfer {a b c r : Prop} (i : a ↔ b) (j : c ↔ r) : (a → c) ↔ (b → r) :=
    ⟨fun h x => j.mp (h (i.mpr x)),fun h x => j.mpr (h (i.mp x))⟩
  have change {a b c r : Prop} (i : a ↔ b) (j : c ↔ r) : (a ↔ c) ↔ (b ↔ r) :=
    ⟨fun h => i.symm.trans (h.trans j),fun h => i.trans (h.trans j.symm)⟩
  refine via_all d fun dw => transfer (carry_radial p s d m dw) ?_
  refine change (d.edge dw dx) (via_exists d fun dc =>
    and_congr (carry_times p s d m dw dy dc) ?_)
  exact via_exists d fun dh => and_congr (d.origin dh) (carry_plus p s d m m dc dh)

theorem carry_form (sign : Bool) :
    Carries D (Projective.form Q e sign) (Projective.form P g sign) := by
  intro x y z u v w dx dy dz
  refine via_exists d fun da => and_congr (carry_pairing p s d m dx dy da) ?_
  cases sign
  · exact carry_plus p s d m da dz m
  · exact carry_plus p s d m m da dz

theorem carry_cube (dx : D x u) (dy : D y v) : Seed.Cube Q e x y ↔ Seed.Cube P g u v :=
  via_exists d fun dk => and_congr (carry_times p s d m dx dx dk)
    (carry_times p s d m dk dx dy)

#print axioms via_exists
#print axioms via_all
#print axioms push_anchor
#print axioms carry_star
#print axioms carry_form
#print axioms carry_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
