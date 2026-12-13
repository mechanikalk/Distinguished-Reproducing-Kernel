import NativeIntrinsicTestConverses
import NativeIntrinsicTestMarked

/-! Incidence motions on a single section suffice to identify the geometry. Saturation at the origin then carries calibration to the entire measurement graph. -/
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


def Saturated (A : X → X → X → Prop) (o : X) :=
  ∀ D, Bridge (Mutual A) (Mutual A) D → CentralLabels A D o → Transport A D

def OriginTests (A : X → X → X → Prop) (e f o : X) :=
  let Q := Mutual A
  TableCentre A o ∧ (∃ r, TestPair A r e) ∧ Thin Q ∧ TwoSections Q e f o ∧
    (ExchangeAxes Q e f ∧ Sweep Q e) ∧ RayRead Q e f o A ∧ Saturated A o

theorem ray_origin_iff (h : FactorGeometry Q e f o) (ray : RayRead Q e f o A)
    (m : RowMeasure Q e f o o x q t) (z : X) :
    A o x z ↔ (A o o o ∧ z=q) ∨ (A o o e ∧ z=t) := by
  have ro := zero_axis (e:=e) h.spine.origin
  obtain ⟨_,_,_,_,only⟩ := h.arithmetic.values o x
  obtain ⟨rfl,rfl⟩ := only _ _ m
  have conflict (a : A o o o) (b : A o o e) : False :=
    h.spine.unit (ray.2.2 o ro _ _ a b ▸ h.spine.origin)
  have tag {y} (a : A o x y) := ray.2.1 o ro x y a
  constructor
  · intro a
    obtain ⟨_,_,n,b⟩ := tag a
    obtain ⟨rfl,rfl⟩ := only _ _ n
    exact b
  obtain ⟨y,w⟩ := ray.1 o ro x
  obtain ⟨_,_,n,b⟩ := tag w
  obtain ⟨rfl,rfl⟩ := only _ _ n
  rintro (⟨l,rfl⟩|⟨l,rfl⟩)
  · exact (b.resolve_right fun v => conflict l v.1).2 ▸ w
  exact (b.resolve_left fun v => conflict v.1 l).2 ▸ w

theorem saturated_carry (h : FactorGeometry (Mutual A) e f o)
    (ray : RayRead (Mutual A) e f o A) (s : Saturated A o) :
    CarryRead (Mutual A) e f o A := by
  intro D m
  have p := h.spine
  have d := Transport.touches m o
  have g : Bridge (Mutual A) (Mutual A) D :=
    ⟨d.left,d.right,fun u v => (h.1 _ _).symm.trans ((d.edge u v).trans (h.1 _ _))⟩
  apply s D g
  intro x y dx z
  obtain ⟨_,_,k,_⟩ := h.arithmetic.values o x
  have t := (transport_labels (drawn_form p)).mp m
  have l := (ray_measure h t (p.bridge_pin g) dx _ _).mp k
  exact (ray_origin_iff h ray k z).trans (ray_origin_iff h ray l z).symm

theorem sections_geometry (c : TableCentre A o) (t : ∃ r, TestPair A r e)
    (thin : Thin (Mutual A)) (sec : TwoSections (Mutual A) e f o)
    (ax : ExchangeAxes (Mutual A) e f) (sweep : Sweep (Mutual A) e)
    (ray : RayRead (Mutual A) e f o A) : FactorGeometry (Mutual A) e f o := by
  obtain ⟨r,test⟩ := t
  obtain ⟨_,z⟩ := ray.1 e (.inl rfl) r
  obtain ⟨_,d,l,k,_⟩ := test.1
  have hit := mutual_pair test ((d.2.2 k l _).mp z)
  have ne : ¬ Origin (Mutual A) e := fun h => h r ⟨hit.2,hit.1⟩
  obtain ⟨_,b,ef,_⟩ := ax
  have nf : ¬ Origin (Mutual A) f := fun h => ne ((b.origin ef).mpr h)
  have ho := mutual_centre c
  have read := section_resolve ho ne nf sec ax
  obtain ⟨_,ee⟩ := ray.1 e (.inl rfl) e
  obtain ⟨_,_,a,_⟩ := ray.2.1 e (.inl rfl) _ _ ee
  have w := offset_balance ho ne ⟨hit.2,hit.1⟩ hit a
  obtain ⟨_,_,m,start,_⟩ := w
  have rot := slice_rotation ho (fun t => ⟨t.2,t.1⟩) ax ne (m.stays start) read thin sweep
  have core : MotionCore (Mutual A) e f o :=
    ⟨ho,fun _ t => ⟨t.2,t.1⟩,ax,rot,read⟩
  have p := offset_spine core ne w
  exact spine_geometry p (mutual_anchor p test hit)

theorem tests_geometry (c : TableCentre A o) (t : ∃ r, TestPair A r e)
    (thin : Thin (Mutual A)) (sec : TwoSections (Mutual A) e f o)
    (act : SectionActions A e f o) (ray : RayRead (Mutual A) e f o A) :
    FactorGeometry (Mutual A) e f o := by
  obtain ⟨r,test⟩ := t
  obtain ⟨_,z⟩ := ray.1 e (.inl rfl) r
  obtain ⟨_,d,l,k,_⟩ := test.1
  have hit := mutual_pair test ((d.2.2 k l _).mp z)
  have ne : ¬ Origin (Mutual A) e := fun h => h r ⟨hit.2,hit.1⟩
  have core := section_core c ne thin sec act
  obtain ⟨_,ee⟩ := ray.1 e (.inl rfl) e
  obtain ⟨_,_,a,_⟩ := ray.2.1 e (.inl rfl) _ _ ee
  have p := offset_spine core ne (offset_balance core.origin ne ⟨hit.2,hit.1⟩ hit a)
  exact spine_geometry p (mutual_anchor p test hit)

theorem OriginTests.reading (g : OriginTests A e f o) : ReadingTests A e f o := by
  obtain ⟨c,t,thin,sec,⟨ax,sweep⟩,ray,s⟩ := g
  have h := sections_geometry c t thin sec ax sweep ray
  exact graph_tests h ((local_sub_iff h c (fun _ _ k => k.1)).mp
    (ray_extend h ray (saturated_carry h ray s)))

theorem origin_of_tests (g : ReadingTests A e f o) (s : Saturated A o) :
    OriginTests A e f o := by
  have p := g.geometry.spine
  obtain ⟨c,t,thin,sec,_,ray,_⟩ := g
  exact ⟨c,t,thin,sec,⟨p.exchange,p.sweep⟩,ray,s⟩

#print axioms Saturated
#print axioms OriginTests
#print axioms ray_origin_iff
#print axioms saturated_carry
#print axioms sections_geometry
#print axioms tests_geometry
#print axioms OriginTests.reading
#print axioms origin_of_tests
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
