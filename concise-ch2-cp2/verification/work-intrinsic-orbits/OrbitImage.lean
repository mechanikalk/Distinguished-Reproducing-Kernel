import SymEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


/- At each mark a potentially different sample fits the preimage of y.
   M may relate several points to y. -/
def Image (Q : X → X → Prop) (e : X) (U M : X → X → Prop) (y : X) :=
  ∀ j, Mark Q e j → ∃ x, M x y ∧ MotionTest.Fits Q e U x j

def Reports (F : X → X → X) (e o : X) (U M : X → X → Prop) :=
  let P := Links (Entries F)
  ∃ V, RankTest.Readout F e o V ∧
    ∀ y, Image P e U M y → ∃ z, (y=z ∨ F y z=o) ∧ Image P e V Eq z

/- Start with the actual origin row. Each new readout is eligible for
   the same test. The reporting readout V is common to ALL images.
   Each report may use the image itself or a zero in its row. -/
def Lift (F : X → X → X) (e o : X) :=
  let K := Entries F
  let P := Links K
  ∀ U, (U=K o ∨ RankTest.Readout F e o U) → ∀ M N, LinkedPair K M N →
    (∃ y, Image P e U M y) ∧ Reports F e o U M

def Test (F : X → X → X) (e f o : X) :=
  LocalReturn F e f o ∧ Lift F e o

theorem unit_motion (K : X → X → X → Prop) : LinkedPair K Eq Eq := by
  have line : LineMotion (Links K) Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  exact ⟨line,line,by rintro _ _ _ _ rfl rfl _; exact ⟨Iff.rfl,Iff.rfl⟩⟩

theorem image_of (h : Intersects Q e U x) (m : M x y) : Image Q e U M y :=
  fun j mj => ⟨x,m,h j mj⟩

theorem identity_image : Image Q e U Eq y ↔ Intersects Q e U y := by
  constructor
  · intro h j mj
    obtain ⟨_,rfl,z⟩ := h j mj
    exact z
  exact fun h => image_of h rfl

theorem axis_motion (p : Spine (Links K) e f o) (g : LinkedPair K M N)
    (rx : Radial (Links K) e x) (m : M x y) : Radial (Links K) e y :=
  p.parallel_axis g.parallel (g.fixes p.origin p.pin) rx m

theorem motion_single (p : Spine (Links K) e f o) (g : LinkedPair K M N)
    (rx : Radial (Links K) e x) (h : M x y) (k : M x z) : z=y := by
  obtain ⟨_,me⟩ := g.1.1 e
  exact p.axis (axis_motion p g rx h) (pin_rows p g g me me k h)

theorem image_iff (p : Spine (Links K) e f o) (g : LinkedPair K M N)
    (rx : Radial (Links K) e x) (m : M x y) :
    Image (Links K) e U M y ↔ Intersects (Links K) e U x := by
  constructor
  · intro h j mj
    obtain ⟨a,t,v⟩ := h j mj
    obtain rfl := motion_single p (linked_reverse g) (axis_motion p g rx m) m t
    exact v
  exact fun h => image_of h m

theorem first_row (F : X → X → X) (r : ReturnsAt (Entries F) e f o) (x : X) :
    F o x=e :=
  ((exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)) o x e).mpr (origin_const r.spine x)

theorem first_image (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Intersects (Links (Entries F)) e (Entries F o) e := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have l := flag_lift p
  intro j mj u hu
  have eq : e=u := (first_row F r j).symm.trans hu
  obtain rfl := eq
  obtain ⟨v,rfl⟩ := l.onto j
  have mv := (lift_mark_iff l p (ae:=east p) rfl v).mpr mj
  obtain ⟨w,rad,_⟩ := radius_exists (twin_mobile (flag_tests d) (flag_twin d)) mv
  exact ⟨w.point,e,(lift_radius_iff l p (ae:=east p) rfl v w).mp rad,.inl rfl,.inl rfl⟩

#print axioms Image
#print axioms Reports
#print axioms Lift
#print axioms Test
#print axioms unit_motion
#print axioms image_of
#print axioms identity_image
#print axioms axis_motion
#print axioms motion_single
#print axioms image_iff
#print axioms first_row
#print axioms first_image
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
