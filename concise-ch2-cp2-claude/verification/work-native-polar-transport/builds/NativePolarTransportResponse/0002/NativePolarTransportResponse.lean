import NativePolarTransportShear
import NativePolarTransportMetric

/-! Test a candidate table on one ordered pair of marked directions everywhere, and on unit areas at the transverse entries of the marked column. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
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

def Tangent (Q : X → X → Prop) (e x y w z : X) :=
  ∃ k, Projective.pairing Q e w y k ∧ ∃ v, ProjectiveScale Q e k x v ∧
    ∃ u, IntrinsicSum Q w v u ∧ ∃ h, Projective.form Q e true x y h ∧ ProjectiveScale Q e h u z

def Response (Q : X → X → Prop) (e f x y u v z : X) :=
  ∀ r s c, Tangent Q e x y u r → Tangent Q e x y v s → Area Q e f r s c → z=c

def Tests (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  (∀ x y, ∃ z, K x y z) ∧
  (∀ x y z, K x y z → Response Q e f x y e f z) ∧
  ∀ o b x z u v, Origin Q o → Grid Q e f o b x → K x e z → Area Q e f u v e →
    Response Q e f x e u v z

def UniformArea (Q : X → X → Prop) (e f : X) (K : X → X → X → Prop) :=
  (∀ x y, ∃ z, K x y z) ∧
  ∀ x y z u v, K x y z → Area Q e f u v e → Response Q e f x y u v z

theorem unit_area (p : Spine Q e f o) : Area Q e f e f e := by
  have m := Seed.moves p.incidence p.moves
  exact ⟨_,_,_,_,_,_,p.row_zero (.inl rfl),p.incidence.mark p.origin,
    p.unit_left (.inl rfl),p.times_zero_left (zero_axis p.origin),
    m.commute p.origin (m.plus_zero (.inl rfl) p.origin)⟩

theorem UniformArea.tests (p : Spine Q e f o) (h : UniformArea Q e f K) :
    Tests Q e f K :=
  ⟨h.1,fun x y z k => h.2 x y z e f k (unit_area p),
    fun _ _ x z u v _ _ k a => h.2 x e z u v k a⟩

theorem tangent_iff (p : Spine Q e f o) (a : Anchor Q e) :
    Tangent Q e x y u v ↔ Stretch Q e f x y u v := by
  have sc := p.incidence.projective_scale p.moves
  have pair := fun (x y z : X) => projective_pair_iff (x:=x) (y:=y) (z:=z) p a
  have form (h : X) : Projective.form Q e true x y h ↔ NativeIncidenceDiagram.Shift Q e f x y h :=
    exists_congr fun _ => and_congr (pair _ _ _) (p.incidence.projective_plus p.moves _ _ _)
  exact exists_congr fun _ => and_congr (pair _ _ _) (exists_congr fun _ =>
    and_congr (sc _ _ _) (exists_congr fun _ => and_congr
      (p.incidence.intrinsic_sum p.moves _ _ _).symm
      (exists_congr fun _ => and_congr (form _) (sc _ _ _))))

theorem Tests.consistent (p : Spine Q e f o) (a : Anchor Q e) (h : Tests Q e f K) :
    Consistent Q e f := by
  intro o' x b ho g
  obtain ⟨z,k⟩ := h.1 x e
  exact ⟨z,fun u v _ _ _ r s m => h.2.2 o' b x z u v ho g k m _ _ _
    ((tangent_iff p a).mpr r) ((tangent_iff p a).mpr s)⟩

#print axioms Tangent
#print axioms Response
#print axioms Tests
#print axioms UniformArea
#print axioms unit_area
#print axioms UniformArea.tests
#print axioms tangent_iff
#print axioms Tests.consistent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
