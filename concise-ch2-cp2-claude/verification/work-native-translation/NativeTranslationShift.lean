import NativeTranslationCancel
import NativeTranslationZero

/-! Recover a translation by proving each round trip fixes every row. A single occurrence of the recording supplies a compatible sum. -/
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

def SaturateRows (Q M : X → X → Prop) (x y : X) := ∃ z, M x z ∧ SameRow Q z y

theorem slide_from_pair (h : AlongPencil Q f M) (g : AlongPencil Q f N)
    (l : ∀ ⦃x y z⦄, M x y → N y z → SameRow Q x z)
    (r : ∀ ⦃x y z⦄, N x y → M y z → SameRow Q x z) : Slide Q f (SaturateRows Q M) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨_,mx⟩ := h.total x
    exact ⟨_,_,mx,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,nx⟩ := g.total y
    obtain ⟨z,mz⟩ := h.total x
    exact ⟨x,z,mz,fun w => (r nx mz w).symm⟩
  · rintro k x y u v nk ⟨a,mx,au⟩ ⟨b,my,bv⟩
    have i : Same Q k a u := fun w _ => au w
    have j : Same Q k b v := fun w _ => bv w
    refine ⟨fun s => link (flip i) (link (h.keep nk s mx my) j),fun s => ?_⟩
    obtain ⟨_,na⟩ := g.total a
    obtain ⟨_,nb⟩ := g.total b
    exact link (fun w _ => l mx na w) (link (g.keep nk (link i (link s (flip j))) na nb)
      (fun w _ => (l my nb w).symm))
  rintro _ _ ⟨_,m,t⟩
  exact link (h.stays m) (fun w _ => t w)

theorem recording_sum (v : Recorded Q e f x y z) : ∃ A, ProbeSum Q A := by
  obtain ⟨_,_,⟨_,_,⟨_,_,_,_,_,h,_⟩,_⟩,_⟩ := v
  exact ⟨_,h⟩

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem along_identity (t : ProbeSum Q A) (inv : A e b o)
    (h : AlongPencil Q f M) (u : M o o) (v : M x y) : SameRow Q x y :=
  fixes_every_row d g₀ h.toRespectsPencils (along_fixed d g₀ h u) t (accessible_radial d g₀ t inv) v

theorem inverse_slide (t : ProbeSum Q A) (inv : A e b o) :
    Slide Q f (SaturateRows Q (A e)) := by
  have l := along_first d g₀ t
  have r := along_last d g₀ t inv
  apply slide_from_pair l r
  · intro _ _ _ u v
    exact along_identity d g₀ t inv (l.compose r) ⟨_,(t.zero d.origin e).2,inv⟩ ⟨_,u,v⟩
  intro _ _ _ u v
  exact along_identity d g₀ t inv (r.compose l) ⟨_,(t.zero d.origin b).1,inv⟩ ⟨_,u,v⟩

theorem derived_slide (h : ProbeSum Q A) : ∃ M, Slide Q f M ∧ M o e := by
  obtain ⟨_,_,_,t,inv⟩ := sum_inverse d g₀ h
  exact ⟨_,inverse_slide d g₀ t inv,_,(t.zero d.origin e).2,fun _ => Iff.rfl⟩

theorem derived_spine (h : ProbeSum Q A) : Spine Q e f o :=
  MotionSketch.spine ⟨d,derived_slide d g₀ h,d.gap_unit g₀⟩

theorem recorded_spine (r : Recorded Q e f x y z) : Spine Q e f o := by
  obtain ⟨_,h⟩ := recording_sum r
  exact derived_spine d g₀ h

#print axioms SaturateRows
#print axioms slide_from_pair
#print axioms recording_sum
#print axioms along_identity
#print axioms inverse_slide
#print axioms derived_slide
#print axioms derived_spine
#print axioms recorded_spine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
