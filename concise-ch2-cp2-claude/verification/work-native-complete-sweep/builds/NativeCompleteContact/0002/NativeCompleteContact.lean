import NativeCompleteLive

/-! One-sided closure under recomputation forces the contact and the unit panel. The stopping predicate is still arbitrary. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}

def SendsToRow (K : X → X → X → Prop) (e f o : X) (B : X → Prop) :=
  ∀ x u v z, Evolve (KernelEdges K) e f o B x u z →
    ConstantRow K o u → ConstantRow K o v → K x v z

theorem KeepsOutput.contact (g : KeepsOutput K e f o B) (send : SendsToRow K e f o B) :
    Anchor (KernelEdges K) e ∧ PanelPin (KernelEdges K) e f o := by
  have p := g.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial (KernelEdges K) e e := .inl rfl
  obtain ⟨_,_,_,h,t,_,tick,stop,_,track⟩ := g.2.1
  have positive := g.positive tick stop track
  have stay := panel_left p (p.unit_left re)
  have row {w} (loop : PanelMove (KernelEdges K) e f o e e w e) : ConstantRow K o w :=
    fun y => g.2.2 o y w ⟨h,t,e,tick,stop,
      (shift_entry p o y e).mpr (p.origin_form y),positive.loops loop stay⟩
  obtain ⟨b,neg⟩ := ops.solve p.origin re (zero_axis p.origin)
  have shift := (p.incidence.projective_plus p.moves _ _ _).mpr (ops.commute p.origin neg)
  have out : Evolve (KernelEdges K) e f o B b e o := ⟨h,t,o,tick,stop,
    (shift_entry p b e o).mpr (p.unit_form neg),positive.zero p⟩
  have edge {w} (loop : PanelMove (KernelEdges K) e f o e e w e) :
      KernelEdges K b w := ⟨o,e,send _ _ _ _ out (row stay) (row loop),row stay⟩
  have hit : KernelEdges K b e := edge stay
  refine ⟨⟨o,b,p.origin,shift.1,shift.2.2.2,hit⟩,?_⟩
  intro w loop
  obtain ⟨_,_,_,_,_,_,grid,_⟩ := id loop
  exact p.axis_unique grid.1 re ((p.change shift.1 (fun u => u _ hit) _ _).mp
    (form_same p (p.symmetric (edge loop)) (p.symmetric hit)))

theorem KeepsOutput.tests (g : KeepsOutput K e f o B) (send : SendsToRow K e f o B) :
    DualTests (KernelEdges K) e f o := by
  obtain ⟨a,pin⟩ := g.contact send
  exact ⟨plane_tests (spine_geometry g.spine a),
    (dilation_abelian g.spine a).mpr (panel_abelian g.spine pin)⟩

#print axioms SendsToRow
#print axioms KeepsOutput.contact
#print axioms KeepsOutput.tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
