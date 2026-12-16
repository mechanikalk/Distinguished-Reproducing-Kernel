import ReturnExcStationary
import ReturnExcMoving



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


/-- Isolation is a theorem about bare incidence and a parallel motion.
    In particular, no calibration, common transverse comparison,
    separation of names or product law appears among the hypotheses. -/
theorem ex_origin (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) : Origin Q o :=
  ex_moving sym step ret loc (ex_exception sym step ret loc turn).2.2.2
    (ex_not_still sym step ret loc turn)

/-- The omitted target is precisely the unique silent point. Every
    other point has an actual contact, constructively. -/
theorem ex_classify (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) :
    ∀ x, (Origin Q x ↔ x=o) ∧ (x=o ∨ ∃ t, Q x t) := by
  have zero := ex_origin sym step ret loc turn
  have ne := ex_live_e sym step
  have pin {x : X} (h : Origin Q x) : x=o := by
    rcases loc x (.inr fun ⟨z,_,xz⟩ => h z xz) with eq|⟨_,_,p,ex⟩
    · exact eq
    exact (ne ((sc_origin p ex).mpr h)).elim
  intro x
  refine ⟨⟨pin,fun eq => eq.symm ▸ zero⟩,?_⟩
  obtain ⟨y,D,d,xy,a,r,row⟩ := turn x
  rcases loc a r with eq|⟨_,_,p,ea⟩
  · subst a
    exact .inl (pin ((d.origin xy).mpr (fun t yt => zero t ((row t).mpr yt))))
  obtain ⟨b,be⟩ := (ex_contact sym step ret).1
  obtain ⟨c,bc⟩ := p.2.1.1 b
  obtain ⟨t,tc⟩ := d.right c
  exact .inr ⟨t,(d.edge xy tc).mpr ((row c).mp ((p.2.2 ea bc).mp (sym _ _ be)))⟩

theorem ex_stationary (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (ret : sx_return Q e) (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y) (x : X) :
    rb_still Q x ↔ x=o := by
  obtain ⟨_,_,_,fixed⟩ := ex_exception sym step ret loc turn
  have move := ex_not_still sym step ret loc turn
  refine ⟨?_,fun eq => eq.symm ▸ fixed⟩
  intro h
  have rx : Radial Q e x := by
    right
    rintro ⟨t,et,xt⟩
    exact move (rb_still_next sym (rb_still_next sym h xt) (sym _ _ et))
  rcases loc x rx with eq|⟨_,_,p,ex⟩
  · exact eq
  obtain ⟨b,be⟩ := (ex_contact sym step ret).1
  have row := h _ _ (rb_shift_back p) e ex
  obtain rfl := rx.resolve_right fun n => n ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
  exact (move h).elim

#print axioms ex_origin
#print axioms ex_classify
#print axioms ex_stationary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
