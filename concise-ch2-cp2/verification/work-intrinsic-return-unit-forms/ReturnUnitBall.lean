import ReturnUnitRadial
import ReturnUnitCone

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 30000000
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

open HistoricalGram
variable {s : mg_side Q e f} {q r : X} {A B C U V W : X × X × X}

variable {n : X}

theorem mg_compact (st : Start Q e f o) (h : s.val=e)
    (xx : mg_affine Q e f s x x u) : SquareValue Q e f u ∧ ¬ Origin Q u := by
  have p := st.1.spine
  obtain ⟨_,diag,j⟩ := xx
  have n := diagonal_square p st.from_contact diag
  have add := (mg_pos p h).mp j
  exact ⟨square_sum p st.from_contact (unit_square p) n add,
    norm_sum_live p (unit_square p) n p.unit add⟩

theorem mg_boundary (p : Spine Q e f o) (h : Plus Q e f e s.val o)
    (u0 : Projective.pairing Q e x x n) (xx : mg_affine Q e f s x x u) :
    n=e ↔ Origin Q u := by
  obtain ⟨_,d,j⟩ := xx
  obtain rfl := pair_unique p d u0
  exact norm_equal p ((mg_neg p h).mp j)

/-- The recovered strict order detects the positive side of the cone. -/
theorem mg_inside (st : Start Q e f o) (h : Plus Q e f e s.val o)
    (u0 : Projective.pairing Q e x x n) (xx : mg_affine Q e f s x x u) :
    NormLess Q e n e ↔ SquareValue Q e f u ∧ ¬ Origin Q u := by
  have p := st.1.spine
  have eq := mg_boundary p h u0 xx
  have test := norm_test p st.from_contact n e
  obtain ⟨_,d,j⟩ := xx
  have add := (mg_neg p h).mp j
  have z := pair_unique p d u0
  have nu : Plus Q e f n u e := z ▸ add
  constructor
  · rintro ⟨l,ne⟩
    obtain ⟨_,v,a⟩ := test.mp l
    obtain rfl := (Seed.moves p.incidence p.moves).cancel p.origin a nu
    exact ⟨v,fun i => ne (eq.mpr i)⟩
  exact fun ⟨v,l⟩ => ⟨test.mpr ⟨u,v,nu⟩,fun i => l (eq.mp i)⟩

theorem mg_can_measure (st : Start Q e f o)
    (xx : mg_affine Q e f s x x u) :
    (∃ q t, mg_measure Q e f s x o q t) ↔ ¬ Origin Q u := by
  have p := st.1.spine
  constructor
  · rintro ⟨_,_,m⟩
    exact ((mg_radial p xx).mp m).1
  intro live
  obtain ⟨q,t,m,_⟩ := (mg_valid st xx (mg_origin p s o).1).mp ⟨live,p.unit⟩
  exact ⟨q,t,m⟩

theorem mg_sphere (st : Start Q e f o) (h : Plus Q e f e s.val o)
    (xx : Projective.pairing Q e x x n) :
    n=e ↔ ¬ ∃ q t, mg_measure Q e f s x o q t := by
  have p := st.1.spine
  obtain ⟨_,ru,a⟩ := mg_affine_value p s x x
  have eq := mg_boundary p h xx a
  have dom := mg_can_measure st a
  refine ⟨fun l w => dom.mp w (eq.mp l),?_⟩
  intro no
  exact eq.mpr ((p.split ru).resolve_right (fun z => no (dom.mpr z)))

theorem mg_retained (st : Start Q e f o)
    (xx : mg_affine Q e f s x x u) (obs : mg_measure Q e f s x o q t) :
    SquareValue Q e f t ↔ SquareValue Q e f u := by
  have p := st.1.spine
  have m : NormsCentral Q e f := fun _ _ _ v => cx_ab st v
  have tu := ((mg_radial p xx).mp obs).2.2
  exact ⟨fun h => square_inverse p m h tu,fun h => square_inverse p m h (cx_ab st tu)⟩

/-- The open ball is recognized by one measurement using the recovered order. -/
theorem mg_ball (st : Start Q e f o) (h : Plus Q e f e s.val o)
    (xx : Projective.pairing Q e x x n) :
    NormLess Q e n e ↔ ∃ q t, mg_measure Q e f s x o q t ∧ SquareValue Q e f t := by
  obtain ⟨_,_,a⟩ := mg_affine_value st.1.spine s x x
  refine (mg_inside st h xx a).trans ⟨?_,?_⟩
  · rintro ⟨sq,live⟩
    obtain ⟨q,t,m⟩ := (mg_can_measure st a).mpr live
    exact ⟨q,t,m,(mg_retained st a m).mpr sq⟩
  rintro ⟨q,t,m,sq⟩
  exact ⟨(mg_retained st a m).mp sq,(mg_can_measure st a).mp ⟨q,t,m⟩⟩

#print axioms mg_compact
#print axioms mg_boundary
#print axioms mg_inside
#print axioms mg_can_measure
#print axioms mg_sphere
#print axioms mg_retained
#print axioms mg_ball
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
