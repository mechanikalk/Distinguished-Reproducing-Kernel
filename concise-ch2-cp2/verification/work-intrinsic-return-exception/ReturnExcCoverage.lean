import ReturnExcProjection
import ReturnExcPaths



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


/-- A regular orbit for every radial target contradicts the zero
    projection. Both contact cases use the same intersection argument. -/
theorem ex_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have ne := ex_live_e sym step
  have stop {k z : X} (off : ¬ Aligned Q e k) (ze : Q z e) (kz : sx_quiet Q k z) : False := by
    refine ex_intersect sym step ret (ex_live ne axes turn k) ?_ ?_ ze kz
      (fun _ a b => off (ex_two sym axes turn ne ret a b))
    · intro t kt et
      exact off (ex_transitive sym axes turn ⟨t,et,fun _ => Iff.rfl⟩
        (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩))
    intro t kt w kw
    exact ex_transitive sym axes turn (total_aligned_flip ⟨t,kt,fun _ => Iff.rfl⟩)
      ⟨w,kw,fun _ => Iff.rfl⟩
  rcases ex_decide sym step ret e with ⟨t,r,et⟩|q
  · obtain ⟨f,_,ef⟩ := sx_live ne ret
    have fe := ex_reverse sym axes turn ef
    have ft := ex_along sym axes turn (show Aligned Q e t from ⟨t,r,fun _ => Iff.rfl⟩) fe
    exact stop (fun a => (ex_along sym axes turn (total_aligned_flip a) ef) t r et)
      (sym _ _ et) ft
  obtain ⟨b,be⟩ := (ex_contact sym step ret).1
  exact stop (fun a => ex_along sym axes turn a q e (.inl rfl) be)
    be (ex_self sym axes turn q b)

/-- The point omitted by the orbit is forced onto the reference axis.
    It is fixed under every paired action, up to identical rows. -/
theorem ex_exception (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  have no := ex_no_cover sym step ret turn
  have lost : ¬ ∃ P R, sc_pair Q P R ∧ P e o :=
    fun p => no fun _ r => (loc _ r).elim (fun eq => eq.symm ▸ p) id
  have neq : e≠o := fun eq => lost ⟨_,_,sc_refl Q,eq⟩
  have miss : ¬ ∃ z, Q e z ∧ Q o z := by
    intro t
    apply no
    intro a ra
    exact (loc _ ra).resolve_left fun eq =>
      (ra.resolve_left (fun h => neq (h.trans eq))) (eq.symm ▸ t)
  refine ⟨neq,miss,lost,?_⟩
  intro P R p z oz
  obtain ⟨a,ra,row⟩ := (p.1.2.2 oz e).mp ⟨o,.inr miss,fun _ => Iff.rfl⟩
  rcases loc a ra with eq|⟨_,_,m,ea⟩
  · exact eq ▸ row
  obtain ⟨_,n,go⟩ := ge_saturate m
  exact (lost ⟨_,_,sc_join n (rb_shift_back p),z,go _ _ _ ea row,oz⟩).elim

#print axioms ex_no_cover
#print axioms ex_exception
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
