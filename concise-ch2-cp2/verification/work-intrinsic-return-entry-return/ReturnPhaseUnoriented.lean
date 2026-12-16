import ReturnPhaseClosure

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- No choice of orientation on the non-real pair is required. A
square root of the incoming unitary fixes or exchanges the pair. -/
theorem zph_units (p : Spine Q e f o) (m : NormsCentral Q e f)
    (root : ∀ a, Radial Q e a → ∃ r, Times Q e f r r a)
    (ij : Adjoint Q e f i j)
    (pair : ∀ {x y z}, Adjoint Q e f x y → Times Q e f x y e →
      Times Q e f x i z → Times Q e f i x z ∨ Times Q e f j x z)
    (ab : Adjoint Q e f a b) (unit : Times Q e f a b e) :
    CommutesAt Q e f i a := by
  obtain ⟨x,xx⟩ := root _ ab.radial
  obtain ⟨y,xy,one⟩ := zph_lift p m xx ab unit
  obtain ⟨_,xi⟩ := p.product xy.radial ij.radial
  obtain ⟨_,ai⟩ := p.product ab.radial ij.radial
  have xxi := commute_reassociate p xx xi ai
  refine ⟨_,?_,ai⟩
  rcases pair xy one xi with ix|jx
  · exact commute_reassociate p ix xx (p.associate xi ix xxi)
  obtain ⟨_,xj,ix⟩ := zph_swap p ij xy one xi jx
  exact commute_reassociate p ix xx (p.associate xj jx xxi)

/-- The trace of any scalar is central once products of norms are
self-adjoint. The skew remainder uses the Cayley transform. -/
theorem zph_centre (p : Spine Q e f o) (m : NormsCentral Q e f)
    (ri : Radial Q e i)
    (units : ∀ {a b}, Adjoint Q e f a b → Times Q e f a b e → CommutesAt Q e f i a) :
    ScalarCentre Q e f i := by
  intro x z ix
  have rx := (product_axes ix).2
  obtain ⟨_,a⟩ := adjoint_exists p rx
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,tr⟩ := ops.sum_exists p.origin rx a.1
  obtain ⟨_,double⟩ := ops.sum_exists p.origin rx rx
  obtain ⟨_,_,bd,zero,rest⟩ := skew_split p a tr double
  have fixed := ScalarCentre.at_point p (fun h => trace_centre p m a tr h) tr.1 ri
  obtain ⟨_,ix',xi⟩ := skew_halve p ri double
    (skew_sum p rest fixed (skew_commute p ri units bd zero))
  exact p.incidence.rays.single ix' ix ▸ xi

/-- Exactly the scalar commutativity test. Two families of readings
must return to their respective classes. A product of norms must be
fixed under adjoint. One non-real reading can move around its two
orientations under every unitary conjugation. -/
theorem zph_iff (p : Spine Q e f o)
    (root : ∀ a, Radial Q e a → ∃ r, Times Q e f r r a)
    (ij : Adjoint Q e f i j) (ne : i ≠ j) :
    Abelian Q e f ↔
      (∀ {a b c}, SquareValue Q e f a → SquareValue Q e f b →
        Times Q e f a b c → Adjoint Q e f c c) ∧
      ∀ {x y z}, Adjoint Q e f x y → Times Q e f x y e →
        Times Q e f x i z → Times Q e f i x z ∨ Times Q e f j x z := by
  constructor
  · intro ab
    refine ⟨?_,fun _ _ h => .inl (ab h)⟩
    rintro _ _ _ ⟨_,_,a,u⟩ ⟨_,_,b,v⟩ h
    exact (a.product p (a.reverse p) u u).product p
      (b.product p (b.reverse p) v v) h (ab h)
  rintro ⟨fixed,pair⟩
  have m : NormsCentral Q e f := zph_norms p fixed
  exact fun {_ _ _} u => centre_abelian p m ij ne
    (fun h => zph_centre p m ij.radial (fun a b => zph_units p m root ij pair a b) h) u

#print axioms zph_units
#print axioms zph_centre
#print axioms zph_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

