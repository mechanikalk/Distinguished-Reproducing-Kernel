import NativeHomogeneousFree

/-! Before measuring any endpoint, the two extreme inputs survive every positive length. Feeding those outputs back forces the contact and commutativity. -/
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

variable {M N D : X → X → Prop}

theorem LoosePlane.emit (g : LoosePlane Q e f o)
    (k : PanelMove Q e f o e e z e) (stay : PanelMove Q e f o e e e e) :
    GeometricOutput Q e f o o z := by
  obtain ⟨_,_,m,start,_⟩ := g.2.2.2.2.2.2
  obtain ⟨_,tick⟩ := m.total e
  exact ⟨_,_,_,m,start,start,tick,allLoops k stay⟩

theorem geometric_active (g : LoosePlane Q e f o) (r : GeometricReturn Q e f o) :
    ¬ Origin Q e := by
  intro he
  have eq := g.collapse he e
  have fq := g.collapse he f
  subst e f
  have re : Radial Q o o := .inl rfl
  have grid : Grid Q o o o o o := ⟨re,re,ident,o,o,⟨ident,ident⟩,re,ident,ident⟩
  have move : PanelMove Q o o o o o o o := ⟨_,_,_,_,grid,grid,grid,grid,fun _ _ t => t⟩
  have self := g.emit move move
  exact he _ (r o o re self self)

theorem geometric_pin (g : LoosePlane Q e f o) (r : GeometricReturn Q e f o) :
    Anchor Q e ∧ PanelPin Q e f o := by
  have p := g.spine (geometric_active g r)
  obtain ⟨M,x,m,me,mx⟩ := g.2.2.2.2.2.2
  obtain ⟨_,tick⟩ := m.total e
  have rx := (p.low x).mpr (flip (m.stays mx))
  have dx : GeometricOutput Q e f o x o := ⟨_,_,_,m,me,mx,tick,allZero p⟩
  have stay := panel_left p (p.unit_left (show Radial Q e e from .inl rfl))
  have hit := r x e rx dx (g.emit stay stay)
  refine ⟨⟨o,x,p.origin,rx,negate_reverse p (along_adds p p.upright m me mx),hit⟩,fun z v => ?_⟩
  have side := r x z rx dx (g.emit v stay)
  obtain ⟨_,_,_,_,_,_,grid,_⟩ := v
  exact p.axis_unique grid.1 (.inl rfl) ((p.change rx (fun h => h _ hit) _ _).mp
    (form_same p (p.symmetric side) (p.symmetric hit)))

theorem geometric_tests (g : LoosePlane Q e f o) (r : GeometricReturn Q e f o) :
    DualTests Q e f o := by
  have p := g.spine (geometric_active g r)
  obtain ⟨a,pin⟩ := geometric_pin g r
  exact ⟨plane_tests (spine_geometry p a),(dilation_abelian p a).mpr (panel_abelian p pin)⟩

#print axioms LoosePlane.emit
#print axioms geometric_active
#print axioms geometric_pin
#print axioms geometric_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
