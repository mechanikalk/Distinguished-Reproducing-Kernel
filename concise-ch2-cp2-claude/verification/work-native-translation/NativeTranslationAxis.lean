import NativeTranslationTest

/-! Use the oblique image to fix a second orbit. The two fixed axes together determine the observation of any rotated pencil. -/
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

variable (d : MotionCore Q e f o) (g₀ : Gap Q f o)
include d g₀

theorem axis_pull (m : Bridge Q Q M) (r : PreservesReading Q M D e)
    (s : PreservesReading Q M D f) (ma : M a e) : FixedRows Q o a D := by
  intro x y i t
  obtain ⟨u,mu⟩ := m.left x
  obtain ⟨v,mv⟩ := m.left y
  have iu := image_under m ma (d.bridge_origin m) mu i (fun _ => d.pin_origin) d.origin
  have iv := (d.gap_low g₀ v).mpr (link ((d.gap_low g₀ u).mp iu) (s t mu mv))
  obtain rfl := d.gap_unique g₀ iu iv (r t mu mv)
  exact m.flip.same_row mu mv

theorem first_fixed (h : RespectsPencils Q D) (l : FixedRows Q o f D)
    (s : ProbeSum Q A) : ∀ ⦃x y⦄, D x y → Same Q e x y := by
  obtain ⟨_,z⟩ := s.total e f
  obtain ⟨_,w,m,mf,r⟩ := tilt_corner d g₀ (sum_skew d g₀ s z)
  obtain ⟨a,ma⟩ := m.right e
  have v := axis_pull d g₀ m (preserve_first d g₀ h m mf r.1 l)
    (preserve_second d g₀ h m mf r.2 l) ma
  have id : Bridge Q Q Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by
    rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  exact fun _ _ t => preserve_first d g₀ h id rfl (tilt_source d g₀ m mf r ma) v t rfl rfl

theorem from_transverse (h : RespectsPencils Q D) (l : FixedRows Q o f D)
    (s : ProbeSum Q A) : FixedRows Q o e D := by
  have r := first_fixed d g₀ h l s
  have id : Bridge Q Q Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by
    rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  exact axis_pull d g₀ id (by rintro _ _ _ _ t rfl rfl; exact r t)
    (preserve_second d g₀ h id rfl (upright_live d g₀) l) rfl

theorem all_readings (h : RespectsPencils Q D) (l : FixedRows Q o f D)
    (s : ProbeSum Q A) (m : Bridge Q Q M) : PreservesReading Q M D e := by
  obtain ⟨_,me⟩ := m.left e
  obtain ⟨_,mf⟩ := m.left f
  rcases bridge_visible d g₀ m me mf with a|b
  · exact preserve_first d g₀ h m me a (from_transverse d g₀ h l s)
  exact preserve_first d g₀ h m mf b l

theorem fixes_every_row (h : RespectsPencils Q D) (l : FixedRows Q o f D)
    (s : ProbeSum Q A) (rad : ∀ z, ImagePoint Q e o z → Radial Q e z)
    (t : D x y) : SameRow Q x y := by
  intro k
  obtain ⟨_,_,m,mk,i,_⟩ := d.orbits k
  obtain ⟨_,mx⟩ := m.left x
  obtain ⟨_,my⟩ := m.left y
  exact (m.edge mx mk).trans ((all_readings d g₀ h l s m t mx my _ (rad _ i)).trans (m.edge my mk).symm)

#print axioms axis_pull
#print axioms first_fixed
#print axioms from_transverse
#print axioms all_readings
#print axioms fixes_every_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
