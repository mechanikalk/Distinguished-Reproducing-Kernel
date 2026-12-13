import NativeTranslationLabels
import NativeTranslationShift

/-! The recorded pivot column forces resolution. Only the fully silent case needs to be excluded, and one returned edge implication does this. -/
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

theorem equal_probe_read (s : Same Q e x y) : SameProbes Q x e y e := by
  intro _ m
  constructor
  · rintro ⟨_,d,t⟩
    exact ⟨_,d,(s _ (m.ray d)).mp t⟩
  rintro ⟨_,d,t⟩
  exact ⟨_,d,(s _ (m.ray d)).mpr t⟩

variable (h : SectionTest Q e f o)
include h

theorem SectionTest.ground : Same Q f o e := by
  have k := (h.labels e e (label_refl Q e)).2.1
  exact fun t r => ⟨fun v => (h.origin _ v).elim,fun v => (k t r (h.high_image r) v).elim⟩

theorem SectionTest.active (hit : Q x y) : ¬ Origin Q e := by
  intro z
  obtain ⟨_,_,m,mx,i,_⟩ := h.orbits x
  obtain ⟨b,my⟩ := m.left y
  have v := (m.edge mx my).mp hit
  rcases i with rfl|⟨_,l,lo,la⟩
  · exact h.origin b v
  have nb : ¬ Origin Q b := fun u => u _ (h.symmetric _ _ v)
  have s : Same Q b o e :=
    fun _ _ => ⟨fun r => (h.origin _ r).elim,fun r => (z _ r).elim⟩
  exact h.origin b (((l.compare nb lo la).mp s b (.inl rfl)).mpr v)

theorem SectionTest.read (x : X) : ∃ a, Radial Q e a ∧ Same Q e a x := by
  obtain ⟨a,ra,s,_⟩ := section_probe h.column x
  have force (ne : ¬ Origin Q e) : Same Q e a x := by
    obtain ⟨b,rb,u⟩ := section_read ne h.symmetric h.recognize h.column x
    have g : SameProbes Q b e a e := fun _ m =>
      (equal_probe_read u _ m).trans (s _ m)
    exact h.recognize b a rb ra g ▸ u
  exact ⟨a,ra,fun _ rt => ⟨fun v => (force (h.active v) _ rt).mp v,
    fun v => (force (h.active v) _ rt).mpr v⟩⟩

theorem SectionTest.motion : MotionCore Q e f o := by
  refine ⟨h.origin,h.reverse,h.exchange,h.orbits,?_⟩
  intro x
  obtain ⟨a,ra,g⟩ := h.read x
  refine ⟨a,h.radial_image ra,g,?_⟩
  intro b t u
  exact (h.labels b a ⟨equal_probe_read (link u (flip g)),
    section_dilation h.recognize h.column ra⟩).2.2 (.inl t)

theorem SectionTest.spine (ne : ¬ Origin Q e) : Spine Q e f o := by
  obtain ⟨_,v⟩ := h.column e
  exact recorded_spine h.motion ⟨e,ne,h.ground⟩ v

theorem SectionTest.one (z : Origin Q e) (x : X) : x=o :=
  h.pin (fun _ g => h.active g z)

theorem SectionTest.edge_active (g : ∀ x y, KernelEdges (Recorded Q e f) x y → Q x y) :
    ¬ Origin Q e := by
  intro z
  have v (x y : X) : Recorded Q e f x y o := by
    obtain ⟨a,p⟩ := h.column x
    exact (h.one z a) ▸ ((h.one z e).trans (h.one z y).symm ▸ p : Recorded Q e f x y a)
  exact h.origin o (g o o ⟨o,o,v o o,v o⟩)

#print axioms equal_probe_read
#print axioms SectionTest.ground
#print axioms SectionTest.active
#print axioms SectionTest.read
#print axioms SectionTest.motion
#print axioms SectionTest.spine
#print axioms SectionTest.one
#print axioms SectionTest.edge_active
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
