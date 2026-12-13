import NativeWholeReturn
import NativeWholePin
import NativeWholeSite

/-! A clock reading is accepted if every simultaneous reading from the same input returns. A single accepted positive run forces commutativity. -/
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
variable {G F H : (X → X → Prop) → Prop}

def CommonReturn (Q : X → X → Prop) (G : (X → X → Prop) → Prop) (e f o t : X) :=
  ∀ h u, ShiftEntry Q e f o e e h → PanelTrack Q e f o h h u t →
    ReturnTo Q G e f o u

def Recompute (Q : X → X → Prop) (G : (X → X → Prop) → Prop) (e f o : X) :=
  Evolve Q e f o (CommonReturn Q G e f o)

def Update (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  Recompute Q (ProbeSymmetry Q) e f o

def Repeated (K : X → X → X → Prop) (e f o : X) :=
  IncidenceSite (KernelEdges K) e f o ∧ Populated K ∧ Agree K (Update K e f o)

theorem uniform_product (p : Spine Q e f o) (a : Anchor Q e)
    (tick : ShiftEntry Q e f o e e h) (clock : PositiveTrack Q e f o h t)
    (test : CommonReturn Q (ProbeSymmetry Q) e f o t) : Abelian Q e f := by
  have ok {z} (k : PanelTrack Q e f o h h z t) :=
    (return_to_iff p a).mp (test h z tick k)
  obtain ⟨rt,nt,only⟩ := exhaustion_rigid p a (ok clock.diagonal)
  obtain ⟨_,path,last⟩ := clock
  exact fun {_ _ _} m => pin_at_abelian p rt nt
    (fun _ loop => only _ (ok (path.step (panel_trans p last loop) last))) m

theorem retained_tests
    (g : Retained K e f o (CommonReturn (KernelEdges K) (ProbeSymmetry (KernelEdges K)) e f o)) :
    DualTests (KernelEdges K) e f o := by
  obtain ⟨_,_,_,_,_,_,tick,test,_,run⟩ := g.2.1
  exact ⟨plane_tests (spine_geometry g.spine g.anchor),(dilation_abelian g.spine g.anchor).mpr
    (uniform_product g.spine g.anchor tick (g.positive tick test run) test)⟩

theorem Repeated.retained (g : Repeated K e f o) :
    Retained K e f o (CommonReturn (KernelEdges K) (ProbeSymmetry (KernelEdges K)) e f o) := by
  obtain ⟨inc,⟨x,y,z,h⟩,eq⟩ := g
  exact ⟨inc,⟨x,y,z,(eq x y z).mp h⟩,fun a b c => (eq a b c).mpr⟩

theorem Repeated.tests (g : Repeated K e f o) : DualTests (KernelEdges K) e f o :=
  retained_tests g.retained

#print axioms CommonReturn
#print axioms Recompute
#print axioms Update
#print axioms Repeated
#print axioms uniform_product
#print axioms retained_tests
#print axioms Repeated.retained
#print axioms Repeated.tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
