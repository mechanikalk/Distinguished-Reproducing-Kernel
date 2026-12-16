import ReturnUnitSynthesis

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

variable {H J M : X → X → Prop}

/-- A single positive contact already isolates the reached row.
    This statement allows all multiplicities of point names. -/
theorem wa_row (p : pmv_pair Q H J) (ei : H e i) (ia : H i a) (ix : Q i x) :
    ∃ y, J x y ∧ Q a y ∧ ∀ z, Aligned Q e z → Q z y → SameRow Q z a := by
  obtain ⟨y,xy⟩ := p.2.1.1 x
  have ay := p.2.2 ia xy ix
  refine ⟨y,xy,ay,?_⟩
  intro z ez zy
  have zi := (p.1.2.2 ei z).mp (total_aligned_flip ez)
  exact ge_touch ((p.1.2.2 ia z).mp zi) zy ay

theorem wa_positive (distinct : DistinctAxis Q e) (ra : Radial Q e a)
    (p : pmv_pair Q H J) (ei : H e i) (ia : H i a) (ix : Q i x) :
    ∃ y, J x y ∧ ∀ z, Aligned Q e z → Q z y → z=a := by
  obtain ⟨y,xy,_,row⟩ := wa_row p ei ia ix
  exact ⟨y,xy,fun z ez zy => distinct ra (row z ez zy)⟩

/-- The old isolation condition places the target precisely on the
    second application of the very motion that produced the hit. -/
theorem wa_reach (p : pmv_pair Q H J) (hit : Chain H Q e x)
    (xy : J x y) (pin : ∀ z, Aligned Q e z → Q z y → z=a) :
    ∃ i, H e i ∧ H i a ∧ Q i x := by
  obtain ⟨i,ei,ix⟩ := hit
  obtain ⟨z,iz⟩ := p.1.1 i
  have za := pin z ((p.1.2.2 iz e).mp (p.1.aligned ei)) (p.2.2 iz xy ix)
  exact ⟨i,ei,za ▸ iz,ix⟩

/-- Without a turn test the contact and the entire second leg
    disappear from the axial clause. A single contact at the unit
    supplies the needed columns for all nonexceptional targets. -/
theorem wa_simple (distinct : DistinctAxis Q e) (ek : Q e k) :
    sgl_axis Q e o ↔
      ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ Chain H H e a := by
  constructor
  · intro r a ra
    rcases r a ra with eq|⟨H,J,x,y,p,h,xy,pin⟩
    · exact .inl eq
    exact .inr ⟨H,J,p,(sgl_witness p h xy pin).1⟩
  intro r a ra
  rcases r a ra with eq|⟨H,J,p,i,ei,ia⟩
  · exact .inl eq
  obtain ⟨x,kx⟩ := p.2.1.1 k
  have ix := p.2.2 ei kx ek
  obtain ⟨y,xy,pin⟩ := wa_positive distinct ra p ei ia ix
  exact .inr ⟨H,J,x,y,p,⟨i,ei,ix⟩,xy,pin⟩

theorem wa_distinct (fr : sgl_frame Q e o M) : DistinctAxis Q e := by
  have seed := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  have z := (cf_empty seed).1
  intro x y r row
  exact rs_names z (ex_live_e seed.1 seed.2.1) seed.2.2.1 r row

#print axioms wa_row
#print axioms wa_positive
#print axioms wa_reach
#print axioms wa_simple
#print axioms wa_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
