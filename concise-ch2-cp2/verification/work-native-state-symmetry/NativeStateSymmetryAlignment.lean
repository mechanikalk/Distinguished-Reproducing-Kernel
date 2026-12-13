import NativeStateSymmetrySymmetry

/-! A correspondence of incidences can be adjusted to carry the entire state, both signed tables, both metrics and the arithmetic together. -/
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

def CoherentMove (D Q P : X → X → Prop) (e g : X) (K L : X → X → X → Prop) :=
  Bridge Q P D ∧ D e g ∧ Corresponds D K L ∧ Corresponds D (Residue K) (Residue L) ∧
  OperationsAlong D Q P e g ∧
  (∀ sign, Carries D (Dual Q e sign) (Dual P g sign)) ∧
  (∀ sign, Carries D (Projective.quadrance Q e sign) (Projective.quadrance P g sign)) ∧
  (∀ sign, Carries D (Projective.spread Q e sign) (Projective.spread P g sign)) ∧
  (∀ sign x y u v, D x u → D y v → (Projective.domain Q e sign x y ↔ Projective.domain P g sign u v))

theorem align (h : Pointed Q e) (k : Pointed P g) (d : Bridge Q P D) :
    ∃ S, Bridge Q P S ∧ S e g := by
  obtain ⟨b,m⟩ := d.left e
  have t := normal_image d m ((unit_classification h).mp h).1
  obtain ⟨_,l,w⟩ := (orbit_iff k).mpr t
  exact ⟨_,compose_bridge d l.flip,b,m,w⟩

variable (k₁ : RealizesTable Q e f o K) (k₂ : RealizesTable P g i j L)
include k₁ k₂

theorem coherent_iff : CoherentMove D Q P e g K L ↔ Corresponds D K L := by
  refine ⟨fun h => h.2.2.1,fun c => ?_⟩
  obtain ⟨d,m⟩ := (state_iff k₁ k₂).mp c
  have p := k₁.spine
  have s := k₂.spine
  exact ⟨d,m,c,c.residue,carry_operations p s d m,fun b => carry_dual p s d m b,
    fun b => carry_quadrance p s d m b,fun b => carry_spread p s d m b,
    fun b _ _ _ _ => carry_domain p s d m b⟩

theorem equivalent_states : (∃ D, Bridge Q P D) ↔ ∃ D, CoherentMove D Q P e g K L := by
  refine ⟨?_,fun ⟨_,h⟩ => ⟨_,h.1⟩⟩
  rintro ⟨_,d⟩
  obtain ⟨_,c⟩ := align (e:=e) (g:=g) ⟨_,_,k₁.presents⟩ ⟨_,_,k₂.presents⟩ d
  exact ⟨_,(coherent_iff k₁ k₂).mpr ((state_iff k₁ k₂).mpr c)⟩

theorem equivalent_tables :
    (∃ D, Corresponds D K L) ↔ ∃ D, Bridge Q P D :=
  ⟨fun ⟨_,c⟩ => ⟨_,((state_iff k₁ k₂).mp c).1⟩,
    fun h => ((equivalent_states k₁ k₂).mp h).imp fun _ t => t.2.2.1⟩

#print axioms CoherentMove
#print axioms align
#print axioms coherent_iff
#print axioms equivalent_states
#print axioms equivalent_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
