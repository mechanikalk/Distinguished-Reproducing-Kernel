import ReturnComplexBase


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

/-- Opposite input on the original names, including aliases of a row. -/
def cs_face_neg (Q : X → X → Prop) (y b : X) :=
  ∃ o, Origin Q o ∧ IntrinsicSum Q y b o

/-- Change one face by reversing a column and taking its reciprocal.
    The extended reciprocal leaves zero at zero. -/
def cs_face_turn (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) (x y z : X) :=
  ∃ b, cs_face_neg Q y b ∧ ∃ a, K x b a ∧ FlipLabel Q e a z

/-- Read the whole change of face from one table, without a mark. -/
def cs_face_other (K : X → X → X → Prop) (x y z : X) :=
  ∃ o e, ConstantRow K o e ∧ cs_face_turn (Links K) e K x y z

theorem cs_face_at (g : gr_base Q e o M) :
    cs_face_neg Q y b ↔ po_neg Q o y b := by
  constructor
  · rintro ⟨r,hr,d⟩
    exact (uf_classify g r).1.mp hr ▸ d
  exact fun d => ⟨o,(gr_origin g).1,d⟩

theorem cs_face_action (q : po_datum Q) :
    Bridge Q Q (cs_face_neg Q) ∧ (∀ x y, cs_face_neg Q x y → cs_face_neg Q y x) ∧
      ∀ x y, cs_face_neg Q x y → (UnitInterior Q x ↔ UnitInterior Q y) := by
  obtain ⟨_,_,_,g⟩ := q
  have m := po_opposite g
  have sym : ∀ x y, cs_face_neg Q x y → cs_face_neg Q y x :=
    fun _ _ d => (cs_face_at g).mpr (m.2 ((cs_face_at g).mp d))
  have all : ∀ x, ∃ y, cs_face_neg Q x y := fun x =>
    (m.1.1.1 x).imp (fun _ h => (cs_face_at g).mpr h)
  have b : Bridge Q Q (cs_face_neg Q) :=
    ⟨all,fun x => (all x).imp (sym x),fun p t =>
      m.1.2.2 ((cs_face_at g).mp p) ((cs_face_at g).mp t)⟩
  exact ⟨b,sym,fun _ _ d => dc_interior_map b g.1 d⟩

/-- Both tests have the same meaning before choosing a polarity. -/
theorem cs_face_core (q : po_datum Q) :
    Equivalent (cs_face_neg (po_core Q)) (cs_face_neg Q) ∧
    Equivalent (FlipLabel (po_core Q) e) (FlipLabel Q e) := by
  have move {P : X → X → Prop} (v : Equivalent (po_core Q) P) :
      Equivalent (cs_face_neg (po_core Q)) (cs_face_neg P) ∧
      Equivalent (FlipLabel (po_core Q) e) (FlipLabel P e) :=
    ⟨fun i j => exists_congr fun z => and_congr (v.origin z) (v.sum i j z),
      fun i j => or_congr (and_congr (v.origin i) (v.origin j)) (v.inverse e i j)⟩
  rcases po_sides q with ⟨v,_⟩|⟨v,_⟩
  · exact move v
  obtain ⟨_,_,_,g⟩ := q
  obtain ⟨p,t⟩ := move (fun i j => (v i j).trans (po_at g i j))
  have org := po_opposite g
  exact ⟨fun i j => (p i j).trans (exists_congr fun _ => and_congr (po_org g org) (po_sum g)),
    fun i j => (t i j).trans
      (or_congr (and_congr (po_org g org) (po_org g org)) (po_inverse g))⟩

#print axioms cs_face_neg
#print axioms cs_face_turn
#print axioms cs_face_other
#print axioms cs_face_at
#print axioms cs_face_action
#print axioms cs_face_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
