import NativeAxialSelectionBound

/-! A transport fixing the marked unit acts consistently across the entire scalar ray once one scalar is distinct from its adjoint. -/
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

variable (h : FactorGeometry Q e f o) (vA : RowGraph Q e f o A) (c : Abelian Q e f)
include h vA c

theorem axial_branch (d : Transport A D) (de : D e e) (rx : Radial Q e x) (dx : D x y) :
    x=y ∨ Adjoint Q e f x y := by
  have b := reading_bridge h vA d
  have all := (graph_local h vA).1
  obtain ⟨_,l⟩ := all o x
  obtain ⟨_,r⟩ := all x e
  exact (marks_adjoint h vA c rx (push_radial h.spine b de dx rx)).mp
    ⟨⟨_,l,(d.2.2 (h.spine.bridge_pin b) dx _).mp l⟩,_,r,(d.2.2 dx de _).mp r⟩

theorem axial_mixed (d : Transport A D) (de : D e e)
    (a : Adjoint Q e f i j) (di : D i i) (b : Adjoint Q e f x y) (dx : D x y) :
    x=y ∨ i=j := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨w,s⟩ := ops.sum_exists p.origin a.radial b.radial
  obtain ⟨_,ds⟩ := d.1 w
  have t := (add _ _ _).mp ((carry_plus p p (reading_bridge h vA d) de di dx ds).mp
    ((add _ _ _).mpr s))
  rcases axial_branch h vA c d de s.1 ds with eq|adj
  · exact .inl (ops.cancel p.origin s (eq.symm ▸ t))
  obtain ⟨_,u⟩ := ops.sum_exists p.origin a.1 b.1
  have eq := adjoint_unique p (a.add p b s u) adj
  exact .inr (ops.cancel p.origin (ops.commute p.origin t) (ops.commute p.origin (eq ▸ u)))

theorem axial_action (a : Adjoint Q e f i j) (ne : i≠j) (d : Transport A D) (de : D e e) :
    (∀ {x y}, Radial Q e x → D x y → x=y) ∨
    (∀ {x y}, Radial Q e x → D x y → Adjoint Q e f x y) := by
  obtain ⟨_,di⟩ := d.1 i
  rcases axial_branch h vA c d de a.radial di with rfl|k
  · left
    intro x y rx dx
    rcases axial_branch h vA c d de rx dx with eq|b
    · exact eq
    exact (axial_mixed h vA c d de a di b dx).resolve_right ne
  have dj : D i j := adjoint_unique h.spine k a ▸ di
  right
  intro x y rx dx
  rcases axial_branch h vA c d de rx dx with rfl|b
  · obtain ⟨_,b⟩ := adjoint_exists h.spine rx
    have eq := (axial_mixed h vA c d de b dx a dj).resolve_left ne
    exact eq.symm ▸ b
  exact b

#print axioms axial_branch
#print axioms axial_mixed
#print axioms axial_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
