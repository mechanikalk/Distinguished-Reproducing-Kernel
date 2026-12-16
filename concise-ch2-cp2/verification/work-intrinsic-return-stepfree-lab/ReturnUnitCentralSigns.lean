import ReturnUnitCentralNorm
import ReturnUnitSigns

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

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- Both roots preserve every simultaneous pairing. On point rows
    their actions are the identity and geometric negation. -/
theorem mg_central_sign_action (p : Spine Q e f o) (r : mg_side Q e f)
    (sc : ∀ {x y}, M x y → ProjectiveScale Q e r.val x y) :
    (∀ {x y}, M x y → SameRow Q x y) ∨ (∀ {x y}, M x y → IntrinsicSum Q x y o) := by
  rcases mg_cases p r with eq|neg
  · left
    intro x y m
    have sx : ProjectiveScale Q e e x y :=
      Eq.mp (congrArg (fun v => ProjectiveScale Q e v x y) eq) (sc m)
    exact pj_same p (mg_central_one Q e x) sx
  right
  intro x y m
  obtain ⟨z,sum⟩ := sum_full p x y
  have eq := pj_zero p p.origin
    (add_scaled p (sc m) sum ((p.incidence.projective_plus p.moves _ _ _).mpr neg))
  exact eq ▸ sum

/-- Among total relations, exactly the scalar signs commute with all
    pairing isometries, preserve forward contacts and square to the
    identity on rows. The square is a separate test. -/
theorem mg_central_signs_iff (s : Start Q e f o) (all : ∀ x, ∃ y, M x y) :
    mg_central Q e M ∧ mg_central_contacts Q M ∧ mg_central_involutive Q M ↔
    ∃ r : mg_side Q e f, ∀ {x y}, M x y → ProjectiveScale Q e r.val x y := by
  have p := s.1.spine
  constructor
  · rintro ⟨c,h,i⟩
    obtain ⟨_,a,t,sc⟩ := (mg_central_classify s).mp ⟨(mg_central_preserves s all c h).1,c,i⟩
    exact ⟨⟨a,t⟩,sc⟩
  rintro ⟨r,sc⟩
  obtain ⟨_,c,i⟩ := (mg_central_classify s).mpr ⟨all,r.val,r.property,sc⟩
  refine ⟨c,?_,i⟩
  rcases mg_central_sign_action p r sc with same|neg
  · intro x y u v m n xy
    exact p.symmetric ((same n u).mp (p.symmetric ((same m y).mp xy)))
  exact fun m n => ((negate_bridge p).edge (neg m) (neg n)).mp

/-- The scalar sign in the classification is uniquely determined
    on the original label carrier. -/
theorem mg_central_sign_unique (p : Spine Q e f o) (all : ∀ x, ∃ y, M x y)
    (r t : mg_side Q e f)
    (a : ∀ {x y}, M x y → ProjectiveScale Q e r.val x y)
    (b : ∀ {x y}, M x y → ProjectiveScale Q e t.val x y) : r=t := by
  obtain ⟨_,m⟩ := all e
  exact Subtype.ext (fixed_scale p p.unit (a m) (b m))

/-- Each sign acts on all point labels. -/
theorem mg_central_sign_realized (s : Start Q e f o) (r : mg_side Q e f) :
    ∃ M, (∀ x, ∃ y, M x y) ∧ mg_central Q e M ∧ mg_central_contacts Q M ∧
      mg_central_involutive Q M ∧ (∀ x y, M x y ↔ ProjectiveScale Q e r.val x y) := by
  have all := scale_full s.1.spine (product_axes r.property).1
  obtain ⟨c,h,i⟩ := (mg_central_signs_iff s all).mpr ⟨r,fun v => v⟩
  exact ⟨_,all,c,h,i,fun _ _ => Iff.rfl⟩

#print axioms mg_central_sign_action
#print axioms mg_central_signs_iff
#print axioms mg_central_sign_unique
#print axioms mg_central_sign_realized
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
