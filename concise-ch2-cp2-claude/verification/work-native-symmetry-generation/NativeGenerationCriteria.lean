import NativeGenerationState

/-! For comparison with the supported levels, test a point of
the derived equator for coverage and the sequence conditions.
No selected motion, prescribed phase or cubic label rule is supplied. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

def Verified (K : X → X → X → Prop) :=
  ∃ e f b j, let Q := TableEdges K
    Planar Q e f ∧ Calibration Q e K b ∧ Equator (ReadQ K) j ∧
    Basis.Coverage Q e j ∧ Basis.SelectedLimits Q e f j

theorem Verified.state (k : Verified K) : State K := by
  obtain ⟨e,f,b,_,h,c,_⟩ := k
  exact ⟨e,f,b,h,c⟩

theorem verified_iff : Verified K ↔ Direction.Returns K := by
  constructor
  · intro v
    have k := state_iff.mp v.state
    obtain ⟨e,f,b,j,h,c,test,cover,lim⟩ := v
    have d := planar_iff.mp h
    obtain ⟨i,m⟩ := Direction.plane_iff.mp d
    have a := (calibration_iff m b).mp c
    have r := recognize m.panel a
    have ch := (produced_iff m.panel).mp (.inl (reads r).1)
    obtain ⟨S,sel,first⟩ := (equator_selection m ch b a).mp test
    refine ⟨k,e,f,S,⟨(r.unit e).mpr rfl,d⟩,sel,?_⟩
    intro x sx
    obtain rfl := unit_unique m.panel m.bootstrap.clean
      ((selected_iff m.panel m.bootstrap.clean b a).mp sel) sx first
    exact ⟨cover,lim⟩
  · intro k
    obtain ⟨e,f,i,_,b,h,m,_,_,_,r,_,a⟩ := k.output
    have ch := (produced_iff m.panel).mp (.inl (reads r).1)
    exact ⟨e,f,b,i,planar_iff.mpr m.plane,(calibration_iff m b).mpr a,
      (equator_iff m ch).mpr h.turning,h.cover,h.limits⟩

theorem verify_by_spread : Verified K ↔
    ∃ e f b j, let Q := TableEdges K
      Planar Q e f ∧ Calibration Q e K b ∧ Equator (ReadS K) j ∧
      Basis.Coverage Q e j ∧ Basis.SelectedLimits Q e f j := by
  have same (h : State K) (j : X) : Equator (ReadQ K) j ↔ Equator (ReadS K) j := by
    obtain ⟨_,_,_,_,_,_,g⟩ := h.arithmetic
    exact g j
  constructor
  · rintro ⟨e,f,b,j,h,c,q,r⟩
    exact ⟨e,f,b,j,h,c,(same ⟨e,f,b,h,c⟩ j).mp q,r⟩
  · rintro ⟨e,f,b,j,h,c,s,r⟩
    exact ⟨e,f,b,j,h,c,(same ⟨e,f,b,h,c⟩ j).mpr s,r⟩

#print axioms Verified
#print axioms Verified.state
#print axioms verified_iff
#print axioms verify_by_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
