import NativeHomogeneousFrame
import NativeHomogeneousPanel

/-! Each panel preserves the triple product, including collapsed frames. -/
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


def FrameProduct (Q : X → X → Prop) (e f a b c t : X) :=
  ∃ u, Times Q e f a b u ∧ Times Q e f u c t

theorem frame_front (p : Spine Q e f o) (comm : Abelian Q e f)
    (step : PanelMove Q e f o a b x y) :
    FrameProduct Q e f a b c t ↔ FrameProduct Q e f x y c t := by
  constructor
  · rintro ⟨_,ab,g⟩
    exact ⟨_,panel_sound p comm step ab,g⟩
  rintro ⟨_,xy,g⟩
  obtain ⟨_,_,_,_,ga,gb,_⟩ := id step
  obtain ⟨_,ab⟩ := p.product ga.1 gb.2.1
  exact ⟨_,ab,p.incidence.rays.single xy (panel_sound p comm step ab) ▸ g⟩

theorem frame_rotate (p : Spine Q e f o) (comm : Abelian Q e f) :
    FrameProduct Q e f a b c t ↔ FrameProduct Q e f b c a t := by
  constructor
  · rintro ⟨_,ab,g⟩
    obtain ⟨_,bc⟩ := p.product (product_axes ab).2 (product_axes g).2
    exact ⟨_,bc,comm (mul_chain p ab bc g)⟩
  rintro ⟨_,bc,g⟩
  obtain ⟨_,ab⟩ := p.product (product_axes g).2 (product_axes bc).1
  exact ⟨_,ab,p.associate ab bc (comm g)⟩

theorem frame_outer (p : Spine Q e f o) (comm : Abelian Q e f) :
    FrameProduct Q e f a b c t ↔ FrameProduct Q e f a c b t := by
  have swap {i j k : X} : FrameProduct Q e f i j k t ↔ FrameProduct Q e f j i k t :=
    ⟨fun ⟨_,ij,g⟩ => ⟨_,comm ij,g⟩,fun ⟨_,ji,g⟩ => ⟨_,comm ji,g⟩⟩
  exact swap.trans (frame_rotate p comm)

theorem frame_conservation (p : Spine Q e f o) (comm : Abelian Q e f)
    (path : FramePath Q e f o a b c x y z) (t : X) :
    FrameProduct Q e f a b c t ↔ FrameProduct Q e f x y z t := by
  refine path (fun i j k => FrameProduct Q e f a b c t ↔ FrameProduct Q e f i j k t)
    ⟨?_,?_,?_⟩ Iff.rfl
  · exact fun step g => g.trans (frame_front p comm step)
  · exact fun step g => g.trans ((frame_rotate p comm).trans
      ((frame_front p comm step).trans (frame_rotate p comm).symm))
  exact fun step g => g.trans ((frame_outer p comm).trans
    ((frame_front p comm step).trans (frame_outer p comm).symm))

theorem frame_sound {h : X} (p : Spine Q e f o) (comm : Abelian Q e f)
    (rh : Radial Q e h) (r : FrameRead Q e f o h z) : Cube Q e h z := by
  obtain ⟨_,hh⟩ := p.product rh rh
  obtain ⟨_,cu⟩ := p.product (product_axis hh) rh
  obtain ⟨_,ze,g⟩ := (frame_conservation p comm r.2 _).mp ⟨_,hh,cu⟩
  obtain rfl := p.incidence.rays.single ze (p.unit_right r.1)
  obtain rfl := p.incidence.rays.single g (p.unit_right r.1)
  have mul := p.incidence.projective_times p.moves
  exact ⟨_,(mul _ _ _).mpr hh,(mul _ _ _).mpr cu⟩

#print axioms FrameProduct
#print axioms frame_front
#print axioms frame_rotate
#print axioms frame_outer
#print axioms frame_conservation
#print axioms frame_sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
