import NativeHomogeneousDual

/-! The orbit of the marked unit under exact label transports is the entire intrinsic normal locus. -/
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

def LabelOrbit (K : X → X → X → Prop) (e x : X) :=
  ∃ D, Transport K D ∧ D e x

theorem label_chain (g : Transport K D) (h : Transport K M) : Transport K (Chain D M) := by
  have b := bridge_chain g.bridge h.bridge
  refine ⟨b.left,b.right,?_⟩
  rintro _ _ _ _ ⟨_,l,u⟩ ⟨_,r,v⟩ z
  exact (g.2.2 l r z).trans (h.2.2 u v z)

theorem label_image (g : Transport K D) (dx : D x y) :
    LabelOrbit K e x ↔ LabelOrbit K e y := by
  have back : Transport K (Reverse D) :=
    ⟨g.2.1,g.1,fun l r z => (g.2.2 l r z).symm⟩
  exact ⟨fun ⟨_,m,h⟩ => ⟨_,label_chain m g,x,h,dx⟩,
    fun ⟨_,m,h⟩ => ⟨_,label_chain m back,y,h,dx⟩⟩

theorem label_orbit (d : Datum K e f o) (x : X) :
    LabelOrbit K e x ↔ Normal (KernelEdges K) x := by
  constructor
  · rintro ⟨_,g,h⟩
    obtain ⟨_,_,ho,_,s,k⟩ := d.anchor
    exact normal_image g.bridge h ⟨_,_,ho,s,k⟩
  intro u
  obtain ⟨_,b,g,xb,rb,_⟩ := d.1.2.2.2.2 x
  obtain ⟨p,a,c,k⟩ := datum_iff.mp d
  obtain ⟨M,m,_,_,mb,keep⟩ := phase p a c rb (axial_normal p rb (normal_image g.bridge xb u))
  have test : ProbeSymmetry (KernelEdges K) M :=
    (probe_symmetry_iff p).mpr ⟨m.left,m.right,fun l r => keep _ _ _ _ l r⟩
  exact (label_image g xb).mpr ⟨M,
    ⟨m.left,m.right,fun l r => dual_probes p true k _ _ _ _ (test.2.2 l r)⟩,mb⟩

#print axioms LabelOrbit
#print axioms label_chain
#print axioms label_image
#print axioms label_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
