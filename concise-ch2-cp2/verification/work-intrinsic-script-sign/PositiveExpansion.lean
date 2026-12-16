import PositiveExit
import PositiveWeights

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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


theorem positive_expand_iff (r : ReturnsAt K e f o) :
    positive_expand K e ↔ positive_ladder K e := by
  constructor
  · intro grow x d xx
    rcases axis_split r.spine (Range.paired_output r xx)
        (show Radial (Links K) e e from .inl rfl) with eq|ne
    · subst d
      obtain ⟨_,_,ee,_⟩ := rises r e
      exact ⟨o,e,_,r.1.1 o,ee,ee⟩
    obtain ⟨_,a,y,t,u,_,_,ad,yy,_,tt,au⟩ :=
      grow _ (Release.single d) ⟨x,d,xx,ne,rfl⟩
    change a=d at ad
    subst a
    exact ⟨y,t,u,yy,tt,au⟩
  rintro law S batch ⟨x,d,xx,ne,seen⟩
  have nx := fun h => ne ((Temperature.ball_compact_unit r xx).mpr h)
  obtain ⟨_,_,_,yy,fresh,pow⟩ := positive_fresh_diagonal r law nx xx batch
  exact positive_exit r law batch xx ne seen yy pow fresh

theorem positive_expand_joint (r : ReturnsAt K e f o) :
    positive_joint K ↔ positive_four K e f o ∧ positive_expand K e :=
  (positive_joint_iff r).trans (and_congr Iff.rfl (positive_expand_iff r).symm)

/-- One step in any full reply preserves every old comparison,
    even against labels outside the batch. The new row and its
    next reading are pinned by a previous comparison. -/
theorem positive_extend (r : ReturnsAt K e f o) (grow : positive_expand K e)
    {L : X → X → X → Prop} (reply : FullReply K L)
    {S : X → Prop} (batch : Batch S) (live : ∃ x d, K x x d ∧ d≠e ∧ S d) :
    (∀ x y z, S x → S y → (K x y z ↔ L x y z)) ∧
    ∃ x d y t u, S d ∧ d≠e ∧ L x x d ∧ L y y t ∧ L t t u ∧ K d e u ∧ L d e u ∧
      Batch (fun s => S s ∨ s=t) ∧ ¬ S t ∧ ∀ s, S s → ¬ SameRow (Links K) t s := by
  have agree := MatchesAll.same (datum_full r.datum) reply
  obtain ⟨x,d,y,t,u,xx,ne,seen,yy,fresh,tt,du⟩ := grow S batch live
  refine ⟨fun a b c _ _ => agree a b c,x,d,y,t,u,seen,ne,(agree _ _ _).mp xx,
    (agree _ _ _).mp yy,(agree _ _ _).mp tt,du,(agree _ _ _).mp du,
    Release.insert t batch,fresh,?_⟩
  intro s old same
  have ts := radial_row_pin r.spine (Range.paired_output r yy) same
  exact fresh (ts.symm ▸ old)

/-- From each live point, arbitrarily late new rows furnish
    an entire grid of responses with exact index rigidity. -/
theorem positive_depth (r : ReturnsAt K e f o) (grow : positive_expand K e)
    (nx : ¬ Origin (Links K) x) (xx : K x x d)
    {S : X → Prop} (batch : Batch S) (N : Nat) :
    ∃ y t, ∃ k : Nat, N ≤ k ∧ K y y t ∧ (∀ s, S s → ¬ SameRow (Links K) t s) ∧
    Power (Links K) e f t (2^k) d ∧ ∀ n : Nat, ∃ w, Temperature.Weight K e f y n w ∧
      ∀ a b : Nat, Temperature.Response K e f x a b w ↔ n*b=a*2^k := by
  obtain ⟨y,t,k,le,yy,_,pow,fresh⟩ :=
    positive_fresh_after r ((positive_expand_iff r).mp grow) nx xx batch N
  refine ⟨y,t,k,le,yy,fresh,pow,fun n => ?_⟩
  obtain ⟨w,wt,_⟩ := Temperature.weight r y n
  exact ⟨w,wt,fun _ _ => positive_weights_ratio r xx yy pow nx wt⟩

#print axioms positive_expand_iff
#print axioms positive_expand_joint
#print axioms positive_extend
#print axioms positive_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
