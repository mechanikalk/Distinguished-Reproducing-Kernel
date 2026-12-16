import NativeIntrinsicTestMutual
import NativeIntrinsicTestSlice
import NativeIntrinsicTestNormalize
import NativeIntrinsicTestRay

/-! Test the original measured labels for an exchange and for motion of the unit section. These motions preserve the detected incidence before any projective property is established. -/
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

def SectionActions (A : X → X → X → Prop) (e f o : X) :=
  let Q := Mutual A
  (∃ D, Transport A D ∧ D e f ∧ D f e ∧ ∀ k x, Corner Q e f k → Radial Q k x → D x x) ∧
  ∀ x, Same Q e e x → ∃ S y, Transport A S ∧ S x y ∧ Same Q f o y

def ReadingTests (A : X → X → X → Prop) (e f o : X) :=
  let Q := Mutual A
  TableCentre A o ∧ (∃ r, TestPair A r e) ∧ Thin Q ∧ TwoSections Q e f o ∧
    SectionActions A e f o ∧ RayRead Q e f o A ∧ CarryRead Q e f o A

theorem section_core (c : TableCentre A o) (n : ¬ Origin (Mutual A) e)
    (thin : Thin (Mutual A)) (sec : TwoSections (Mutual A) e f o)
    (act : SectionActions A e f o) : MotionCore (Mutual A) e f o := by
  obtain ⟨⟨_,m,ef,fe,fix⟩,sweep⟩ := act
  have ho := mutual_centre c
  have d := mutual_bridge m
  have nf : ¬ Origin (Mutual A) f := fun h => n ((d.origin ef).mpr h)
  have ax : ExchangeAxes (Mutual A) e f := ⟨_,d,ef,fe,fun a b => fix _ _ a b⟩
  have r := section_resolve ho n nf sec ax
  refine ⟨ho,fun _ t => ⟨t.2,t.1⟩,ax,slice_normalize ho d ef n r thin ?_,r⟩
  intro y h
  obtain ⟨_,_,s,k,l⟩ := sweep y h
  exact ⟨_,_,mutual_bridge s,k,l⟩

theorem ReadingTests.geometry (g : ReadingTests A e f o) : FactorGeometry (Mutual A) e f o := by
  obtain ⟨c,⟨r,t⟩,thin,sec,act,ray,_⟩ := g
  obtain ⟨_,z⟩ := ray.1 e (.inl rfl) r
  obtain ⟨_,d,l,k,_⟩ := t.1
  have hit := mutual_pair t ((d.2.2 k l _).mp z)
  have ne : ¬ Origin (Mutual A) e := fun h => h r ⟨hit.2,hit.1⟩
  have core := section_core c ne thin sec act
  obtain ⟨_,ee⟩ := ray.1 e (.inl rfl) e
  obtain ⟨_,_,a,_⟩ := ray.2.1 e (.inl rfl) _ _ ee
  have p := offset_spine core ne (offset_balance core.origin ne ⟨hit.2,hit.1⟩ hit a)
  exact spine_geometry p (mutual_anchor p t hit)

theorem ReadingTests.graph (g : ReadingTests A e f o) : RowGraph (Mutual A) e f o A :=
  (local_sub_iff g.geometry g.1 (fun _ _ k => k.1)).mp
    (ray_extend g.geometry g.2.2.2.2.2.1 g.2.2.2.2.2.2)

theorem ReadingTests.decode (g : ReadingTests A e f o) :
    AntipodeArithmetic A (Mutual A) e f o ∧ Agree (TableReturn A) A :=
  ⟨antipode_decoder g.geometry g.graph,projection_return g.geometry g.graph⟩

#print axioms SectionActions
#print axioms ReadingTests
#print axioms section_core
#print axioms ReadingTests.geometry
#print axioms ReadingTests.graph
#print axioms ReadingTests.decode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
