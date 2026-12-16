import ScriptSignReturn

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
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
open NativeIncidencePlane (Power)


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

/-- Finite images of functional relations. This stays in Prop and
    does not select a function with codomain Y. -/
theorem script_sign_image {Y : Type} {S : X → Prop} (fs : Batch S)
    (R : X → Y → Prop) (existsAt : ∀ x, S x → ∃ y, R x y)
    (one : ∀ x, S x → ∀ a b, R x a → R x b → a=b) :
    Batch (fun y => ∃ x, S x ∧ R x y) := by
  obtain ⟨T,fin,eq⟩ := fs
  have claim : (∀ x, T x → S x) → Batch (fun y => ∃ x, T x ∧ R x y) := by
    refine fin (fun U => (∀ x, U x → S x) → Batch (fun y => ∃ x, U x ∧ R x y)) ?_ ?_
    · intro _
      exact ⟨fun _ => False,fun _ empty _ => empty,
        fun _ => ⟨fun h => h.elim (fun _ t => t.1),fun h => h.elim⟩⟩
    intro U x ih sub
    have sx := sub x (.inr rfl)
    obtain ⟨a,xa⟩ := existsAt x sx
    apply Release.reindex (Release.insert a (ih (fun t ut => sub t (.inl ut))))
    intro y
    constructor
    · rintro ⟨z,uz|rfl,zy⟩
      · exact .inl ⟨z,uz,zy⟩
      exact .inr (one _ sx _ _ zy xa)
    rintro (⟨z,uz,zy⟩|rfl)
    · exact ⟨z,.inl uz,zy⟩
    exact ⟨x,.inr rfl,xa⟩
  exact Release.reindex (claim (fun x => (eq x).mpr))
    (fun y => exists_congr fun x => and_congr (eq x) Iff.rfl)

theorem script_sign_mark_unique (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (ea : M e a) (eb : M e b) : a=b := by
  exact ordered_scale_unique r.spine r.spine.unit
    ((script_sign_linked_read r m ea).2.2 e a ea)
    ((script_sign_linked_read r m eb).2.2 e a ea) (fun _ => Iff.rfl)

/-- If the first legs agree on a single live input, both legs
    agree on all output rows. Here the input need not be axial. -/
theorem script_sign_determine (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (u : LinkedPair K U V) (nx : ¬ Origin (Links K) x)
    (my : M x y) (uz : U x z) (same : SameRow (Links K) y z) :
    (∀ t a b, M t a → U t b → SameRow (Links K) a b) ∧
    (∀ t a b, N t a → V t b → SameRow (Links K) a b) := by
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨b,eb⟩ := u.1.1 e
  have msc := (script_sign_linked_read r m ea).2.2
  have usc := (script_sign_linked_read r u eb).2.2
  obtain rfl := ordered_scale_unique r.spine nx (msc _ _ my) (usc _ _ uz) same
  constructor
  · intro t l j tl tj
    obtain ⟨v,tv,row⟩ := (script_sign_linked_rows r u eb t l).mp (msc _ _ tl)
    intro w
    obtain ⟨k,kw⟩ := u.2.1.2.1 w
    exact (row w).symm.trans ((u.link tv kw).symm.trans (u.link tj kw))
  exact fun _ _ _ l k => script_sign_match m (script_sign_linked_extend r u eb) msc l k

#print axioms script_sign_image
#print axioms script_sign_mark_unique
#print axioms script_sign_determine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
