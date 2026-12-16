import NativeHomogeneousDual

/-! A single positive run at an arbitrary stopping point forces contact and commutativity. -/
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


variable {M : X → X → Prop} {h : X}

def PositiveTrack (Q : X → X → Prop) (e f o h t : X) :=
  ∃ j, PanelTrack Q e f o h h j j ∧ PanelMove Q e f o j h t e

theorem PositiveTrack.diagonal (r : PositiveTrack Q e f o h t) :
    PanelTrack Q e f o h h t t := by
  obtain ⟨_,track,last⟩ := r
  exact track.step last last

theorem PositiveTrack.loops (r : PositiveTrack Q e f o h t)
    (v : PanelMove Q e f o e e z e) (stay : PanelMove Q e f o e e e e) :
    PanelTrack Q e f o e h z t := by
  obtain ⟨_,track,last⟩ := r
  have prev := track (fun _ y => PanelTrack Q e f o e h e y) .start
    (fun _ _ _ _ w _ tick => w.step stay tick)
  exact prev.step v last

theorem PositiveTrack.zero (p : Spine Q e f o) (r : PositiveTrack Q e f o h t) :
    PanelTrack Q e f o o h o t := by
  obtain ⟨_,track,last⟩ := r
  have ro := zero_axis (e:=e) p.origin
  have re : Radial Q e e := .inl rfl
  let R := fun (_ : X) y => ∃ x, Radial Q e x ∧ PanelTrack Q e f o o h x y
  have flat {x} (rx : Radial Q e x) := panel_flat p rx ro ro re (.inr rfl) (.inl rfl)
  obtain ⟨_,rx,v⟩ := track R ⟨_,re,.start⟩
    (fun _ _ _ _ ⟨_,rw,w⟩ _ tick => ⟨_,ro,w.step (flat rw) tick⟩)
  exact v.step (flat rx) last

def UnrestrictedRun (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop) (h t : X) :=
  let Q := KernelEdges K
  Slide Q f M ∧ M o e ∧ M e h ∧ PositiveTrack Q e f o h t ∧
    ∀ x b, Radial Q e x → M x b → ∀ z, OriginReading K o x z ↔ PanelTrack Q e f o b h z t

def UnrestrictedTest (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Origin Q o ∧ (∀ {x y}, Q x y → Q y x) ∧ Thin Q ∧ TwoSections Q e f o ∧
    ExchangeAxes Q e f ∧ Sweep Q e ∧ Local K ∧ ∃ M h t, UnrestrictedRun K e f o M h t

theorem UnrestrictedTest.loose (g : UnrestrictedTest K e f o) : LoosePlane (KernelEdges K) e f o := by
  obtain ⟨ho,sy,thin,sec,ax,sw,_,_,_,_,m,me,_⟩ := g
  obtain ⟨_,k⟩ := m.onto o
  exact ⟨ho,sy,thin,sec,ax,sw,_,_,slide_relation m,me,k⟩

theorem UnrestrictedRun.emit (g : UnrestrictedRun K e f o M h t)
    (l : Local K) (ho : Origin (KernelEdges K) o)
    (v : PanelMove (KernelEdges K) e f o e e z e)
    (stay : PanelMove (KernelEdges K) e f o e e e e) : ConstantRow K o z := by
  obtain ⟨_,me,_,stop,rule⟩ := g
  exact (observed_origin l ho).mp ((rule o e (zero_axis ho) me z).mpr
    (stop.loops v stay))

theorem UnrestrictedTest.active (g : UnrestrictedTest K e f o) : ¬ Origin (KernelEdges K) e := by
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

theorem UnrestrictedTest.tests (g : UnrestrictedTest K e f o) : DualTests (KernelEdges K) e f o := by
  have p := g.loose.spine g.active
  obtain ⟨ho,sy,thin,sec,ax,sw,l,M,h,t,k⟩ := g
  obtain ⟨m,me,_,stop,rule⟩ := id k
  obtain ⟨x,mx⟩ := m.onto o
  have rx := (p.low x).mpr (flip (m.along mx))
  obtain ⟨⟨v,row⟩,label⟩ := (rule x o rx mx o).mpr (stop.zero p)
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
  exact ⟨⟨ho,sy,thin,sec,ax,sw,M,x,slide_relation m,me,mx,hit⟩,
    (dilation_abelian p anc).mpr (panel_abelian p pin)⟩

#print axioms PositiveTrack
#print axioms PositiveTrack.diagonal
#print axioms PositiveTrack.loops
#print axioms PositiveTrack.zero
#print axioms UnrestrictedRun
#print axioms UnrestrictedTest
#print axioms UnrestrictedTest.loose
#print axioms UnrestrictedRun.emit
#print axioms UnrestrictedTest.active
#print axioms UnrestrictedTest.tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
