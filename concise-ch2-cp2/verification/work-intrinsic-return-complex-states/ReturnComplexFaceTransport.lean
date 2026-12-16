import ReturnComplexFaceSingle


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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}

theorem cs_face_pick (v : cs_face_valid K) :
    ∃ e, DistinctAxis (Links K) e ∧ ∀ i, (∃ o, ConstantRow K o i) ↔ i=e := by
  obtain ⟨e,h|h⟩ := (cs_face_cycle v).2.2.2.2
  · exact ⟨e,h.1.1,(cs_face_unit h.1).1⟩
  exact ⟨e,h.1.1,(cs_face_unit h.1).2.1⟩

/-- Transport the transformation itself, without naming either
    orientation on either table. -/
theorem cs_face_transport (v : cs_face_valid K) (w : cs_face_valid C)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) (p : ir_carry T K C) :
    ir_carry T (cs_face_other K) (cs_face_other C) := by
  obtain ⟨e,a,u⟩ := cs_face_pick v
  obtain ⟨E,b,t⟩ := cs_face_pick w
  have d := tn_links left right p
  obtain ⟨o,row⟩ := (u e).mpr rfl
  obtain ⟨O,j⟩ := left o
  obtain ⟨i,r⟩ := left e
  have target : ConstantRow C O i := by
    intro y
    obtain ⟨x,k⟩ := right y
    exact (p j k r).mp (row x)
  have eq : i=E := (t i).mp ⟨O,target⟩
  subst i
  intro x y z x' y' z' dx dy dz
  refine (cs_face_unmark u x y z).trans (Iff.trans ?_ (cs_face_unmark t x' y' z').symm)
  refine ir_carry_exists d fun db => and_congr ?_ ?_
  · exact ir_carry_exists d fun do' => and_congr (d.origin do') (ir_carry_sum d dy db do')
  exact ir_carry_exists d fun da => and_congr (p dx db da)
    (or_congr (and_congr (d.origin da) (d.origin dz)) (ir_carry_inverse a b d r da dz))

/-- The very same correspondence, including the labels of every
    comparison, works before and after changing face. -/
theorem cs_face_symmetries (v : cs_face_valid K) (w : cs_face_valid C)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) :
    ir_carry T K C ↔ ir_carry T (cs_face_other K) (cs_face_other C) := by
  constructor
  · exact fun p => cs_face_transport v w left right p
  intro t x y z i j k dx dy dz
  obtain ⟨vh,u,_⟩ := cs_face_cycle v
  obtain ⟨wh,q,_⟩ := cs_face_cycle w
  exact (u x y z).symm.trans ((cs_face_transport vh wh left right t dx dy dz).trans (q i j k))

#print axioms cs_face_pick
#print axioms cs_face_transport
#print axioms cs_face_symmetries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
