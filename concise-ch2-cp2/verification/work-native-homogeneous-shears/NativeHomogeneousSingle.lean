import NativeHomogeneousSelect

/-! A second test uses one actual pencil slide and one actual endpoint for every row together. It places no reliance on a universal statement for an empty family of endpoints. -/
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

variable {h : X}

def JointRun (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop) (h t : X) :=
  let Q := KernelEdges K
  Slide Q f M ∧ M o e ∧ M e h ∧ AdmissibleEnd Q e f o h t ∧
    ∀ x b, Radial Q e x → M x b → ∀ z, OriginReading K o x z ↔ PanelTrack Q e f o b h z t

def JointTest (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Origin Q o ∧ (∀ {x y}, Q x y → Q y x) ∧ Thin Q ∧ TwoSections Q e f o ∧
    ExchangeAxes Q e f ∧ Sweep Q e ∧ Local K ∧ ∃ M h t, JointRun K e f o M h t

theorem JointTest.loose (g : JointTest K e f o) : LoosePlane (KernelEdges K) e f o := by
  obtain ⟨ho,sy,thin,sec,ax,sw,_,_,_,_,m,me,_⟩ := g
  obtain ⟨_,k⟩ := m.onto o
  exact ⟨ho,sy,thin,sec,ax,sw,_,_,slide_relation m,me,k⟩

theorem JointRun.emit (g : JointRun K e f o M h t)
    (l : Local K) (ho : Origin (KernelEdges K) o)
    (v : PanelMove (KernelEdges K) e f o e e z e)
    (stay : PanelMove (KernelEdges K) e f o e e e e) : ConstantRow K o z := by
  obtain ⟨_,me,_,stop,rule⟩ := g
  exact (observed_origin l ho).mp ((rule o e (zero_axis ho) me z).mpr
    ((allLoops v stay).2 t stop))

theorem JointTest.active (g : JointTest K e f o) : ¬ Origin (KernelEdges K) e := by
  intro he
  have eq := g.loose.collapse he e
  have fq := g.loose.collapse he f
  subst e f
  obtain ⟨ho,_,_,_,_,_,l,_,_,_,k⟩ := g
  have re : Radial (KernelEdges K) o o := .inl rfl
  have grid : Grid (KernelEdges K) o o o o o := ⟨re,re,ident,o,o,⟨ident,ident⟩,re,ident,ident⟩
  have move : PanelMove (KernelEdges K) o o o o o o o := ⟨_,_,_,_,grid,grid,grid,grid,fun _ _ t => t⟩
  have row := k.emit l ho move move
  exact ho _ ⟨o,o,row o,row⟩

theorem JointTest.tests (g : JointTest K e f o) : DualTests (KernelEdges K) e f o := by
  have p := g.loose.spine g.active
  obtain ⟨ho,_,_,_,_,_,l,M,h,t,k⟩ := g
  obtain ⟨m,me,_,stop,rule⟩ := id k
  obtain ⟨x,mx⟩ := m.onto o
  have rx := (p.low x).mpr (flip (m.along mx))
  obtain ⟨⟨v,row⟩,label⟩ := (rule x o rx mx o).mpr ((allZero p).2 _ stop)
  have stay := panel_left p (p.unit_left (show Radial (KernelEdges K) e e from .inl rfl))
  have edge {z} (r : PanelMove (KernelEdges K) e f o e e z e) : KernelEdges K x z :=
    ⟨o,v,label z (k.emit l ho r stay),row⟩
  have hit := edge stay
  have anc : Anchor (KernelEdges K) e :=
    ⟨o,x,p.origin,rx,negate_reverse p (along_adds p p.upright (slide_relation m) me mx),hit⟩
  have pin : PanelPin (KernelEdges K) e f o := by
    intro z path
    have side := edge path
    obtain ⟨_,_,_,_,_,_,grid,_⟩ := path
    exact p.axis_unique grid.1 (.inl rfl) ((p.change rx (fun u => u _ hit) _ _).mp
      (form_same p (p.symmetric side) (p.symmetric hit)))
  exact ⟨plane_tests (spine_geometry p anc),(dilation_abelian p anc).mpr (panel_abelian p pin)⟩

#print axioms JointRun
#print axioms JointTest
#print axioms JointTest.loose
#print axioms JointRun.emit
#print axioms JointTest.active
#print axioms JointTest.tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
