import NativeSignedMeasuresCoincidence
import NativeSignedMeasuresDiagonal
import NativeSignedMeasuresOrigin

/-! A diagonal reading that acts with one active fixed row forces normalization. The test does not specify the value of that reading. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def HoldsRow (Q : X → X → Prop) (e o t : X) :=
  ∃ D, Generation.Parallel Q D ∧ D o o ∧ D e t ∧ Meets Q D Eq

def DiagonalTest (Q : X → X → Prop) (e o : X) (sign : Bool) :=
  ∃ t, spread Q e sign o o t ∧ HoldsRow Q e o t

theorem holds_row_iff (p : Spine Q e f o) : HoldsRow Q e o t ↔ t=e := by
  have v : Generation.Parallel Q Eq := by
    refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,?_⟩
    rintro _ _ _ _ _ _ rfl rfl
    exact Iff.rfl
  constructor
  · rintro ⟨_,m,mo,mt,w⟩
    exact meet_value p m v mo rfl w mt rfl
  rintro rfl
  exact ⟨Eq,v,rfl,rfl,t,t,t,p.unit,rfl,rfl,fun _ => Iff.rfl⟩

theorem diagonal_test_iff (p : Spine Q e f o) (sign : Bool) :
    DiagonalTest Q e o sign ↔ ContactUnit Q e := by
  constructor
  · rintro ⟨_,s,h⟩
    obtain rfl := (holds_row_iff p).mp h
    exact star_contact p (origin_star p s)
  intro c
  exact ⟨e,(origin_spread_iff p sign e).mpr ((contact_star p).mp c),(holds_row_iff p).mpr rfl⟩

theorem origin_normal (p : Spine Q e f o) (sign : Bool) :
    (spread Q e sign o o e ↔ ContactUnit Q e) ∧
    (quadrance Q e sign o o o ↔ ContactUnit Q e) ∧
    (metric Q e sign o o o e ↔ ContactUnit Q e) := by
  have t := (origin_spread_iff p sign e).trans (contact_star p).symm
  have r (c : ContactUnit Q e) : metric Q e sign o o o e := by
    have u := axial_normal p (.inl rfl) ((contact_iff p).mp c)
    obtain ⟨_,m⟩ := t.mpr c
    exact measured_diagonal p u (reading_domain p m)
  exact ⟨t,⟨fun v => t.mp (origin_quadrance p v),fun c => ⟨_,r c⟩⟩,
    ⟨fun m => t.mp ⟨_,m⟩,r⟩⟩

#print axioms HoldsRow
#print axioms DiagonalTest
#print axioms holds_row_iff
#print axioms diagonal_test_iff
#print axioms origin_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
