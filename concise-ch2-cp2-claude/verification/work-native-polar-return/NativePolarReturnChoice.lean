import NativePolarReturnSquare

/-! The square equation has two geometrically meaningful branches. Self-incidence picks out exactly the opposite branch. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o)
include p

theorem square_choices (m : Times Q e f u u e) : u=e ∨ HalfTurn Q e u := by
  have ru := (product_axes m).1
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,add⟩ := ops.sum_exists p.origin (.inl rfl) ru
  obtain ⟨_,prod⟩ := p.product ru add.1
  have eq := ops.single p.origin (p.left_dist add (p.unit_right ru) m prod)
    (ops.commute p.origin add)
  rw [eq] at prod
  rcases p.split add.1 with h|n
  · exact .inr (half_of_sum p (p.pin h ▸ add))
  exact .inl (p.cancel_right n prod (p.unit_left add.1))

theorem PolarReturn.axial (h : PolarReturn Q e o D) (rx : Radial Q e x) (dx : D x y) :
    Radial Q e y := by
  obtain ⟨_,de⟩ := h.1.left e
  obtain ⟨_,g⟩ := h.1.ray de rx
  have r := (p.pencil (h.pivot p de) (fun z => p.unit ((h.1.origin de).mpr z)) _).mp g.2.2
  exact (p.axis r (h.1.same_row dx g.1)).symm ▸ r

theorem PolarReturn.choice (h : PolarReturn Q e o D) (v : D e u) :
    (u=e ∧ ContactUnit Q e) ∨ (HalfTurn Q e u ∧ Q e e) := by
  rcases square_choices p (h.square p v) with b|b
  · subst u
    obtain ⟨z,w⟩ := (half_turn p).1.total e
    exact .inl ⟨rfl,_,z,half_turn p,w,p.symmetric (h.negative p v w)⟩
  exact .inr ⟨b,((responds_unit h.2 v).mpr b).2⟩

theorem contact_clean (c : ContactUnit Q e) : ∀ x, ¬ Q x x :=
  Polar.clean p (axial_normal p (.inl rfl) ((contact_iff p).mp c))

theorem PolarReturn.sign (h : PolarReturn Q e o D) (v : D e u) :
    (u=e ↔ ¬ Q e e) ∧ (HalfTurn Q e u ↔ Q e e) := by
  have w : HalfTurn Q e u ↔ Q e e :=
    ⟨fun a => ((responds_unit h.2 v).mpr a).2,fun a => (responds_unit h.2 v).mp ⟨.inl rfl,a⟩⟩
  refine ⟨⟨?_,fun n => ((h.choice p v).resolve_right fun j => n j.2).1⟩,w⟩
  intro eq
  subst u
  obtain ⟨z,t⟩ := (half_turn p).1.total e
  exact contact_clean p ⟨_,z,half_turn p,t,p.symmetric (h.negative p v t)⟩ e

#print axioms square_choices
#print axioms PolarReturn.axial
#print axioms PolarReturn.choice
#print axioms contact_clean
#print axioms PolarReturn.sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
