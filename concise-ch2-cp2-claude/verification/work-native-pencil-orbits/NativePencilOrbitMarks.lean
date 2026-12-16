import NativePencilOrbitMirror

/-! Compare only relations on the original carrier. In the geometric test the move to the mark also normalizes it. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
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

def Marks (Q : X → X → Prop) (e f o : X) :=
  Origin Q o ∧ (∀ x, Origin Q x → x=o) ∧
  (∀ x, Radial Q e x ↔ Same Q f o x) ∧
  (∀ a, Radial Q e a → ¬ Origin Q a → ∀ x, Radial Q a x ↔ Radial Q e x) ∧
  (∀ a x, Radial Q e a → Q a x → Q x a) ∧ PencilOrbit Q e o

def Drawing (Q : X → X → Prop) (e f o : X) :=
  Marks Q e f o ∧ ExchangeAxes Q e f ∧ Homogeneous Q e ∧ Step Q e f o ∧ Contact Q e f

theorem Spine.marks (p : Spine Q e f o) : Marks Q e f o :=
  ⟨p.origin,fun _ => p.pin,p.low,fun _ => p.pencil,fun _ _ => p.reverse,p.pencil_orbit⟩

theorem Marks.spine (m : Marks Q e f o) (d : ExchangeAxes Q e f) (h : Homogeneous Q e)
    (n : ¬ Origin Q e) (s : ∃ M, Slide Q f M ∧ M o e) : Spine Q e f o :=
  LocalSpine.spine ⟨m.1,fun g => m.2.1 _ g,n,m.2.2.1,fun r => m.2.2.2.1 _ r,
    fun r => m.2.2.2.2.1 _ _ r,d,h,s,m.2.2.2.2.2⟩

theorem Drawing.spine (d : Drawing Q e f o) : Spine Q e f o := by
  obtain ⟨_,a,s,g,t,hit⟩ := d.2.2.2.1
  exact d.1.spine d.2.1 d.2.2.1 (fun he => he _ (d.1.2.2.2.2.1 a e ((d.1.2.2.1 _).mpr (flip (s.along t))) hit)) ⟨_,s,g⟩

theorem Drawing.plane (d : Drawing Q e f o) : Planar Q e f :=
  d.spine.contact_plane (d.spine.step_iff.mp d.2.2.2.1) d.2.2.2.2

theorem drawing_iff : Drawing Q e f o ↔ Planar Q e f ∧ Origin Q o := by
  refine ⟨fun d => ⟨d.plane,d.1.1⟩,?_⟩
  rintro ⟨d,ho⟩
  have s := spine_of_planar d ho
  exact ⟨s.marks,s.exchange,s.orbits,s.step_iff.mpr d.anchor,contact_of_planar d⟩

#print axioms Marks
#print axioms Drawing
#print axioms Spine.marks
#print axioms Marks.spine
#print axioms Drawing.spine
#print axioms Drawing.plane
#print axioms drawing_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
