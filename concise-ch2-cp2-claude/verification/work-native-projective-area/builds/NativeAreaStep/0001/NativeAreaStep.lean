import NativeAreaSecant

/-! If the first endpoint is a pole, doubling the step gives a regular endpoint. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable (p : ReciprocalPanel Q e f i)
include p

theorem step_exists (clean : ¬ Q e e) (base : NativeIncidenceDiagram.Shift Q e f x y h)
    (nh : ¬ Origin Q h) (v : X) :
    ∃ t d u s, ¬ Origin Q t ∧ Scale Q e f t v d ∧ AddPoint Q e f x d u ∧
      NativeIncidenceDiagram.Shift Q e f u y s ∧ ¬ Origin Q s := by
  obtain ⟨no,m,r,j⟩ := p.toPanel
  obtain ⟨_,_,gv⟩ := m.grid.cover v
  have unit : Scale Q e f e v v := ⟨.inl rfl,_,_,_,_,gv,m.one_times gv.1,m.one_times gv.2.1,gv⟩
  obtain ⟨u,sum⟩ := m.point_add r x v
  obtain ⟨a,top⟩ := m.signed_exists r j true u y
  rcases m.origin_split r (PencilMoves.signed_axis top) with ha|na
  · obtain ⟨t,two⟩ := m.sum_exists ha (.inl rfl) (.inl rfl)
    have nt : ¬ Origin Q t := fun z => clean ((p.toPanel.edge (m.unit_pairing r)).mpr ⟨_,z,two⟩)
    obtain ⟨d,tv⟩ := m.gram_multiple r j two.1 v
    obtain ⟨w,add⟩ := m.point_add r x d
    obtain ⟨b,fin⟩ := m.signed_exists r j true w y
    refine ⟨_,_,_,_,nt,tv,add,fin,fun zero => ?_⟩
    obtain ⟨_,vy⟩ := m.pairing_exists r j v y
    obtain ⟨_,dy⟩ := m.pairing_exists r j d y
    have first := shift_add p base sum vy top
    obtain rfl := m.zero_unique zero ha
    obtain rfl := m.cancel ha (shift_add p base add dy fin) first
    have vv := m.right_dist r j no two (m.one_times (gram_axis vy)) (m.one_times (gram_axis vy))
      (m.gram_scale r j no tv vy dy)
    have eq := m.cancel ha vv (m.plus_zero (gram_axis vy) ha)
    have eq' := m.cancel ha (m.commute ha first) (m.plus_zero (gram_axis vy) (eq.symm ▸ ha))
    exact nh (eq'.symm ▸ eq.symm ▸ ha)
  · exact ⟨_,_,_,_,p.incidence.unit,unit,sum,top,na⟩

#print axioms step_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
