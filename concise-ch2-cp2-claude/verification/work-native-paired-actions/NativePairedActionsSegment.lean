import NativePairedActionsWindow

/-! The origin supplies a second chart point for every nonzero input. At the origin use the unit instead. Both choices exist in the projective division ring. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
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
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem open_width (p : Spine Q e f o) (ex : Plus Q e f e x h) (nh : ¬ Origin Q h) :
    ∃ w, Radial Q e w ∧ Width Q e x w := by
  obtain ⟨w,rw,hw,_⟩ := p.divide_left ex.1 nh (.inl rfl)
  obtain ⟨_,xw⟩ := p.product ((join_iff p).mpr ex).2.1 rw
  exact ⟨w,rw,_,(send_iff p).mpr xw,
    (join_iff p).mpr (p.right_dist ex (p.unit_left rw) xw hw)⟩

theorem chord_exists (p : Spine Q e f o) (ex : Plus Q e f e x h) (nh : ¬ Origin Q h) :
    ∃ w u v t d, Chord Q e x w u v t d := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have rx := ((join_iff p).mpr ex).2.1
  obtain ⟨w,rw,g⟩ := open_width p ex nh
  obtain ⟨u,ru,ne,v,rv,b⟩ : ∃ u, Radial Q e u ∧ x≠u ∧ ∃ v, Radial Q e v ∧ Width Q e u v := by
    rcases p.split rx with zero|nz
    · obtain ⟨_,two⟩ := m.sum_exists p.origin re re
      exact ⟨e,re,fun eq => p.unit (eq ▸ zero),open_width p two (fun hz => p.not_two ⟨_,hz,two⟩)⟩
    · exact ⟨o,zero_axis p.origin,fun eq => nz (eq.symm ▸ p.origin),
        open_width p (m.plus_zero re p.origin) p.unit⟩
  obtain ⟨_,xt⟩ := m.solve p.origin rx ru
  obtain ⟨_,vd⟩ := m.solve p.origin rv rw
  exact ⟨_,_,_,_,_,g,b,(join_iff p).mpr xt,
    fun hz => ne (m.single p.origin (m.plus_zero rx hz) xt),(join_iff p).mpr vd⟩

#print axioms open_width
#print axioms chord_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
