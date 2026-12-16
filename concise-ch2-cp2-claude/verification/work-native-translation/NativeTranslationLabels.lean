import NativeTranslationProbe

/-! Test the labels that can actually occur on a dilation of the pivot. The recorded unit column supplies witnesses. -/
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

def ProbeLabel (Q : X → X → Prop) (e x a : X) :=
  SameProbes Q x e a e ∧ ∃ D, Dilation Q D ∧ D e a

def ChecksLabels (Q : X → X → Prop) (e f o : X) :=
  ∀ x a, ProbeLabel Q e x a → ImagePoint Q e o a ∧ Quiet Q f o a ∧
    ((Quiet Q f o x ∨ Radial Q e x) → x=a)

structure SectionTest (Q : X → X → Prop) (e f o : X) : Prop where
  origin : Origin Q o
  reverse : ∀ {a x}, ImagePoint Q e o a → Q a x → Q x a
  exchange : ExchangeAxes Q e f
  orbits : Rotation Q e o
  column : UnitColumn Q e f
  labels : ChecksLabels Q e f o

theorem checked_labels (p : Spine Q e f o) : ChecksLabels Q e f o := by
  rintro x a ⟨s,_,m,t⟩
  have ra := m.ray t
  exact ⟨(spine_image p a).mpr ra,(spine_quiet p a).mpr ra,fun h =>
    recognize_spine p x a (h.elim (spine_quiet p x).mp id) ra s⟩

theorem section_test (p : Spine Q e f o) : SectionTest Q e f o :=
  let m := motion_converse p
  ⟨p.origin,m.reverse,p.exchange,m.orbits,fun x => recorded_total p x e,checked_labels p⟩

theorem label_refl (Q : X → X → Prop) (e : X) : ProbeLabel Q e e e :=
  ⟨fun _ _ => Iff.rfl,Eq,
    ⟨fun x => ⟨_,rfl⟩,fun h => .inl h,by rintro _ _ _ _ _ _ s rfl rfl; exact s⟩,rfl⟩

variable (h : SectionTest Q e f o)
include h

theorem SectionTest.label (x : X) : ∃ a, ProbeLabel Q e x a := by
  obtain ⟨_,_,s,p⟩ := section_probe h.column x
  exact ⟨_,s,p⟩

theorem SectionTest.recognize : Recognize Q e := by
  intro x y rx ry p
  obtain ⟨a,s,t⟩ := h.label y
  have v : ProbeLabel Q e x a := ⟨fun _ m => (p _ m).trans (s _ m),t⟩
  exact ((h.labels _ _ v).2.2 (.inr rx)).trans ((h.labels _ _ ⟨s,t⟩).2.2 (.inr ry)).symm

theorem SectionTest.radial_image (rx : Radial Q e x) : ImagePoint Q e o x := by
  obtain ⟨a,g⟩ := h.label x
  obtain ⟨i,_,j⟩ := h.labels x a g
  exact (j (.inr rx)).symm ▸ i

theorem SectionTest.symmetric (x y : X) (q : Q x y) : Q y x := by
  obtain ⟨_,_,m,a,i,_⟩ := h.orbits x
  obtain ⟨_,b⟩ := m.left y
  exact (m.edge b a).mpr (h.reverse i ((m.edge a b).mp q))

theorem SectionTest.pin (z : Origin Q x) : x=o := by
  apply h.recognize x o (zero_axis z) (zero_axis h.origin)
  intro D _
  constructor
  · rintro ⟨w,_,hit⟩
    exact (z w hit).elim
  rintro ⟨w,_,hit⟩
  exact (h.origin w hit).elim

theorem SectionTest.high_image (r : Radial Q f x) : ImagePoint Q f o x := by
  obtain ⟨_,m,ef,_⟩ := h.exchange
  obtain ⟨a,t,_,ra⟩ := m.flip.ray ef r
  obtain ⟨_,j⟩ := m.left o
  have mo := h.pin ((m.origin j).mp h.origin) ▸ j
  exact image_under m ef mo t (h.radial_image ra) (fun _ => h.pin) h.origin

#print axioms ProbeLabel
#print axioms ChecksLabels
#print axioms SectionTest
#print axioms checked_labels
#print axioms section_test
#print axioms label_refl
#print axioms SectionTest.label
#print axioms SectionTest.recognize
#print axioms SectionTest.radial_image
#print axioms SectionTest.symmetric
#print axioms SectionTest.pin
#print axioms SectionTest.high_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
