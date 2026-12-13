import NativeTranslationRound

/-! Obtain preservation in both directions and surjectivity on rows using different auxiliary movements for the two implications. -/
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

variable (d : MotionCore Q e f o) (m : PivotMove Q e f o a M)
include d m

theorem PivotMove.slide : Slide Q f (SaturateRows Q M) := by
  obtain ⟨⟨_,l,le⟩,⟨_,r,ra⟩⟩ := m.wings d
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨_,mx⟩ := m.1.total x
    exact ⟨_,_,mx,fun _ => Iff.rfl⟩
  · intro y
    obtain ⟨x,hx⟩ := l.total y
    obtain ⟨z,mz⟩ := m.1.total x
    have s := m.round d (l.compose m.1) ⟨_,le,m.2.1⟩ ⟨_,hx,mz⟩
    exact ⟨x,z,mz,fun w => (s w).symm⟩
  · rintro k x y u v nk ⟨b,mx,au⟩ ⟨c,my,bv⟩
    have i : Same Q k b u := fun w _ => au w
    have j : Same Q k c v := fun w _ => bv w
    refine ⟨fun s => link (flip i) (link (m.1.keep nk s mx my) j),fun s => ?_⟩
    obtain ⟨_,rb⟩ := r.total b
    obtain ⟨_,rc⟩ := r.total c
    have p := m.round d (m.1.compose r) ⟨_,m.2.2.1,ra⟩ ⟨_,mx,rb⟩
    have q := m.round d (m.1.compose r) ⟨_,m.2.2.1,ra⟩ ⟨_,my,rc⟩
    exact link (fun w _ => p w) (link (r.keep nk (link i (link s (flip j))) rb rc)
      (fun w _ => (q w).symm))
  rintro _ _ ⟨_,u,t⟩
  exact link (m.1.stays u) (fun w _ => t w)

theorem PivotMove.spine : Spine Q e f o := by
  have t := m.slide d
  have w : Slide Q f (Reverse (SaturateRows Q M)) :=
    ⟨parallel_reverse t.toParallel,fun v => flip (t.along v)⟩
  exact MotionSketch.spine ⟨d,⟨_,w,o,m.2.1,fun _ => Iff.rfl⟩,d.gap_unit m.gap⟩

theorem PivotMove.adds (t : M x y) : IntrinsicSum Q a x y :=
  along_adds (m.spine d) (d.gap_high m.gap) m.1 m.2.2.1 t

theorem PivotMove.opposite : IntrinsicSum Q a e o := m.adds d m.2.1

#print axioms PivotMove.slide
#print axioms PivotMove.spine
#print axioms PivotMove.adds
#print axioms PivotMove.opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
