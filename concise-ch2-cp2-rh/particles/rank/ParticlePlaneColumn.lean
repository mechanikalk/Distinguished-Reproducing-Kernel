import ParticleFrame
import ParticleBinomial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

/-- Four coefficient rows along each ray, expressed on a single
    common frame. Each column in a row is tested on all inputs. -/
def PlaneExpansion (Q : X → X → Prop) (e o f : X) (F' : X → X → Prop)
    (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : X) : Prop :=
  ∀ x a b A B C D E F G, FramePoint Q e o f x a b → PlaneTerms Q e o a b A B C D E F G →
    ∃ Y Z W, Blend Q e o a b o o v₁ v₂ o o Y ∧ Blend Q e o A B C o v₃ v₄ v₅ o Z ∧
      Blend Q e o D E F G v₆ v₇ v₈ v₉ W ∧ RayLaw Q e o F' x v₀ Y Z W

def PlaneCoefficients (Q : X → X → Prop) (e : X) (v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ : X) : Prop :=
  Aligned Q e v₀ ∧ Aligned Q e v₁ ∧ Aligned Q e v₂ ∧ Aligned Q e v₃ ∧ Aligned Q e v₄ ∧
  Aligned Q e v₅ ∧ Aligned Q e v₆ ∧ Aligned Q e v₇ ∧ Aligned Q e v₈ ∧ Aligned Q e v₉

/-- Recover ten scalar rows common to the whole column by
    expanding the two entries of its actual pairing. -/
theorem particle_plane_column (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (y : X) :
    ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉, PlaneCoefficients Q e v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ ∧
      PlaneExpansion Q e o f (fun x z => K x y z) v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ := by
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  obtain ⟨u,v,ru,rv,pair⟩ := particle_frame_pair w y
  obtain ⟨H,I,J,N,R,S,T,right⟩ := particle_plane_terms w ru rv
  obtain ⟨rh,ri,rj,rn,rR,rs,rT⟩ := particle_plane_aligned w right
  obtain ⟨i,rI,_⟩ := am_total w rr I
  obtain ⟨j,tR,_⟩ := am_total w rt R
  obtain ⟨k,tS,_⟩ := am_total w rt S
  obtain ⟨_,tu,_⟩ := am_total w rt u
  obtain ⟨_,tv,_⟩ := am_total w rt v
  obtain ⟨_,th,_⟩ := am_total w rt H
  obtain ⟨_,ti,_⟩ := am_total w rt i
  obtain ⟨_,tj,_⟩ := am_total w rt J
  refine ⟨e,_,_,_,_,_,N,j,k,T,⟨am_unit,am_closed w tu ru,am_closed w tv rv,
    am_closed w th rh,am_closed w ti (am_closed w rI ri),am_closed w tj rj,
    rn,am_closed w tR rR,am_closed w tS rs,rT⟩,?_⟩
  intro x a b A B C D E F G point left
  obtain ⟨m,au,_⟩ := am_total w point.1 u
  obtain ⟨n,bv,_⟩ := am_total w point.2.1 v
  obtain ⟨z,sum⟩ := (an_group w).reversible.toProbeSum.total m n
  have rz := an_sum_axis w (am_closed w au ru) (am_closed w bv rv) sum
  obtain ⟨p,zz,_⟩ := am_total w rz z
  obtain ⟨_,zzz,_⟩ := am_total w rz p
  obtain ⟨_,tz,_⟩ := am_total w rt z
  obtain ⟨_,tp,_⟩ := am_total w rt p
  obtain ⟨lin,quad,cube⟩ := particle_binomial w two three left right au bv sum zz zzz rI tR tS
  have to' := am_zero_right w rt
  exact ⟨_,_,_,particle_blend_scale w lin tu tv to' to' tz,
    particle_blend_scale w quad th ti tj to' tp,cube,
    particle_column_law w kc two three (pair _ _ _ _ _ _ point au bv sum) zz zzz tz tp⟩

#print axioms PlaneExpansion
#print axioms PlaneCoefficients
#print axioms particle_plane_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
