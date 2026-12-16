import NativeCompleteBook

/-! A common label transport carries rigidity to the new ordered frame. -/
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
variable {D : X → X → Prop}

theorem axes_conjugate (t : Transport K D) (ex : D e x) (fy : D f y)
    (rigid : AxesRigid (KernelEdges K) e f K) : AxesRigid (KernelEdges K) x y K := by
  intro M m xx yy u v uv z
  have rev : Transport K (Reverse D) :=
    ⟨t.2.1,t.1,fun l r w => (t.2.2 l r w).symm⟩
  have fixed := rigid _ (label_chain t (label_chain m rev))
    ⟨x,ex,x,xx,ex⟩ ⟨y,fy,y,yy,fy⟩
  obtain ⟨a,au⟩ := t.2.1 u
  obtain ⟨b,bv⟩ := t.2.1 v
  obtain ⟨c,cz⟩ := t.2.1 z
  have rows := fixed a b ⟨u,au,v,uv,bv⟩
  exact (t.bridge.edge au cz).symm.trans ((rows c).trans (t.bridge.edge bv cz))

theorem pair_rigid (d : Datum K e f o) (nx : Normal (KernelEdges K) x)
    (ny : Normal (KernelEdges K) y) (r : Same (KernelEdges K) x o y) :
    AxesRigid (KernelEdges K) x y K := by
  obtain ⟨_,t,ex,fy⟩ := pair_action d nx ny r
  exact axes_conjugate t ex fy (table_rigid (self_consistent.mpr d))

#print axioms axes_conjugate
#print axioms pair_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
