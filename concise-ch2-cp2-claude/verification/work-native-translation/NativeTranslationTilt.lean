import NativeTranslationLive

/-! A sum of the two distinguished points gives a rotation sending the transverse mark off both axes. -/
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

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem tilt_corner (r : SkewPoint Q e f o x) :
    ∃ M y, Bridge Q Q M ∧ M f y ∧ SkewPoint Q e f o y := by
  obtain ⟨_,a,m,mx,ia,_⟩ := d.orbits x
  have na : ¬ Origin Q a := by
    intro z
    exact r.1 ((d.pin_origin ((m.origin mx).mpr z)).symm ▸ (ident : Same Q e o o))
  obtain ⟨y,my⟩ := m.right e
  obtain ⟨_,n,no',ne⟩ := image_pair na (d.gap_unit g₀) d.origin ia (image_self Q e o)
  have l := transport_parallel m.flip n
  have g := d.bridge_origin m
  obtain ⟨_,b,_,fe,_⟩ := d.exchange
  refine ⟨_,y,bridge_chain b m.flip,⟨e,fe,my⟩,?_,?_⟩
  · exact fun h => r.1 ((l.compare (d.gap_unit g₀) ⟨o,o,g,no',g⟩ ⟨a,e,mx,ne,my⟩).mpr h)
  exact fun h => r.2 ((l.compare (d.gap_high g₀) ⟨o,o,g,no',g⟩ ⟨a,e,mx,ne,my⟩).mpr h)

theorem tilt_source (m : Bridge Q Q M) (mf : M f x) (r : SkewPoint Q e f o x)
    (y' : M y e) : ¬ Same Q e o y := by
  intro q
  have iy := vertical_image d g₀ q
  have ny : ¬ Origin Q y := fun h => d.gap_unit g₀ ((m.origin y').mp h)
  obtain ⟨_,n,no',fy⟩ := image_pair (d.gap_high g₀) ny d.origin (image_self Q f o) iy
  have l := transport_parallel m n
  have g := d.bridge_origin m
  exact r.2 ((l.compare (d.gap_high g₀) ⟨o,o,g,no',g⟩ ⟨f,y,mf,fy,y'⟩).mpr (d.gap_axis g₀))

#print axioms tilt_corner
#print axioms tilt_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
