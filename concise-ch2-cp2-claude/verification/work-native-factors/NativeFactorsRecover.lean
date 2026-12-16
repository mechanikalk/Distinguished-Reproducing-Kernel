import NativeFactorsOrbit

/-! A transported transverse family can miss any prescribed point. Pulling the point back produces the required orbit representative. The full geometry follows before scalar commutativity. -/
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

variable (h : FactorStrip K e f o)
include h

theorem FactorStrip.turns : Rotation (Touches K o) e o := by
  intro x
  obtain ⟨_,s,v⟩ := h.2.2.1 x
  have d := Transport.touches s o
  obtain ⟨y,b⟩ := d.right x
  have q : Quiet (Touches K o) f o y := by
    intro t r i k
    obtain ⟨_,g⟩ := d.left t
    exact v t _ r i g ((d.edge b g).mp k)
  refine ⟨_,_,d.flip,b,h.column.quiet h.origin (fun t => t.swap) h.exchange q,?_⟩
  intro z sz
  obtain ⟨_,g⟩ := h.2.2.2.2.1 x
  obtain ⟨_,j⟩ := d.right e
  have t := (s.2.2 sz j _).mp ((s.2.2 b j _).mpr g)
  exact (h.2.2.2.1 x z _ g t (fun w _ => d.same_row b sz w)).2.1

theorem FactorStrip.spine : Spine (Touches K o) e f o :=
  h.column.spine h.origin (fun t => t.swap) h.exchange h.turns

theorem FactorStrip.anchor : Anchor (Touches K o) e := column_anchor h.spine h.column

theorem FactorStrip.label (x z : X) : K x e z ↔ RowFactor (Touches K o) e f o x e z :=
  (h.2.2.2.2.2.2 _ _).trans (drawn_rows h.spine h.anchor x e z)

omit h in
theorem FactorFixed.form (g : FactorFixed K e f o) :
    Agree K (Projective.form (Touches K o) e true) :=
  fun x y z => (g.2 x y z).trans (drawn_form g.1.spine _ _ _)

#print axioms FactorStrip.turns
#print axioms FactorStrip.spine
#print axioms FactorStrip.anchor
#print axioms FactorStrip.label
#print axioms FactorFixed.form
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
