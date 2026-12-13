import NativeTableResponseMotionData

/-! Each attainable clock position determines a unique radial output in the marked column. The inverse step uses mark separation from projective incidence. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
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

theorem clock_value (p : Spine Q e f o) (a : Anchor Q e) (u : Dilation Q U)
    (run : Run Q e Eq Eq t t) : AxisValue Q e (fun z => Path Q e U Eq z t) := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨_,two⟩ := m.sum_exists p.origin re re
  obtain ⟨_,ux⟩ := u.total e
  have rx := u.ray ux
  obtain ⟨_,sum⟩ := m.sum_exists p.origin re rx
  let R := fun j => Mark Q e j ∧ AxisValue Q e (fun z => Path Q e U Eq z j)
  suffices R t from this.2
  refine run (fun _ _ _ j => R j) (fun _ _ =>
    ⟨depth_unit p,e,re,(start Q e U Eq).path,fun _ g => g.initial p a two⟩) ?_
  rintro _ _ _ _ _ _ ⟨mx,w,rw,path,only⟩ _ tick
  have step := (depth_advance p two mx).mp tick
  obtain ⟨_,prod⟩ := p.product sum.1 rw
  have go (s : X) := advance_iff (s:=s) p u (identity_dilation _) ux rfl (p.unit_right rx) sum rw
  refine ⟨mark_mul p mx (mark_add p (depth_unit p) (depth_unit p) two) step,
    _,product_axis prod,path.next (.inl ((go _).mpr prod)) tick,?_⟩
  intro z out
  obtain ⟨_,prev,adv⟩ := (path_step p a two mx step).mp out
  obtain rfl := only _ prev
  exact p.incidence.rays.single ((go _).mp (adv.elim id advance_identity.mpr)) prod

theorem MotionData.total (d : MotionData K e f o) (x y : X) :
    ∃ z, Radial (KernelEdges K) e z ∧ K x y z := by
  obtain ⟨_,r,g,_⟩ := pair_value d.spine x y
  obtain ⟨_,u,ua⟩ := d.spine.moves.dilations _ r
  have v := motion_iff.mp d
  obtain ⟨_,k,run⟩ := v.clock
  obtain ⟨_,rz,w,_⟩ := clock_value d.spine v.anchor u run
  exact ⟨_,rz,(d.column g u ua _).mpr ⟨_,k,w⟩⟩

#print axioms clock_value
#print axioms MotionData.total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
