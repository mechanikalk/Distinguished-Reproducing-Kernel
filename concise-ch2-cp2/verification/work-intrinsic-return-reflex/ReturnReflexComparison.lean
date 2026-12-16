import ReturnReflexProbes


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

/-- A possible comparison is an equivalence invariant under the
    elementary changes and under replacement of the probes. Only
    one comparison is required to distinguish the unit. -/
def rf_standard (Q : X → X → Prop) (A : X → X → X → X → Prop) (e b : X) :=
  (∀ x y, A x y x y) ∧ (∀ {x y u v}, A x y u v → A u v x y) ∧
  (∀ {x y u v w z}, A x y u v → A u v w z → A x y w z) ∧
  (∀ x y, ev_test Q (A x y)) ∧
  (∀ M, rf_pull Q M e b → ∀ {x y u v i j k l}, A x y u v →
    M x i → M y j → M u k → M v l → A i j k l) ∧
  ∀ z, Radial Q e z → A e b z b → z=e

theorem rf_least (r : rf_standard Q A e b) (h : ev_link Q x y u v) : A x y u v :=
  h _ (r.2.2.2.1 x y) (r.1 x y)

theorem rf_standard_of (p : Spine Q e f o)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) :
    rf_standard Q (ev_link Q) e b := by
  refine ⟨ev_refl Q,fun h => ev_reverse h,fun h j => ev_trans h j,?_,?_,cal⟩
  · intro x y
    exact ⟨fun i j k step h U t v => t.1 i j k step (h U t v),
      fun i j k step h U t v => t.2.1 i j k step (h U t v),
      fun i j h U t v => t.2.2 i j (h U t v)⟩
  intro M m x y u v i j k l h a c d g
  exact ev_natural p ((rf_pull_iff p cal).mp m) h a c d g

/-- Bring a nonzero reading back to the unit. Any extra
    identification there contradicts the one calibration. -/
theorem rf_normalize (p : Spine Q e f o) (ab : Abelian Q e f)
    (r : rf_standard Q A e b) (ra : Radial Q e a) (rc : Radial Q e c)
    (na : ¬ Origin Q a) (h : A a f c f) : a=c := by
  obtain ⟨i,ri,ia,_⟩ := p.divide_right ra na (show Radial Q e e from .inl rfl)
  obtain ⟨t,ct⟩ := p.product rc ri
  have m := rf_pull_of (e:=e) (b:=b) p (ev_pull_change p i b)
  have bf := ev_mark_map p i b
  have u := r.2.2.2.2.1 _ m h (ev_axis_map p (ev_scaled_axis p (ab ia)) b) bf
    (ev_axis_map p (ev_scaled_axis p ct) b) bf
  have eq := r.2.2.2.2.2 t (product_axis ct) u
  have ni : ¬ Origin Q i := fun z =>
    p.unit (p.incidence.rays.single (p.times_zero_left ra) (p.pin z ▸ ia) ▸ p.origin)
  exact p.cancel_right ni (ab ia) (eq ▸ ct)

theorem rf_comparison (p : Spine Q e f o) (r : rf_standard Q A e b) :
    A x y u v ↔ ev_link Q x y u v := by
  have ab : Abelian Q e f := ev_commute p
    ⟨b,fun z rz h => r.2.2.2.2.2 z rz (rf_least r h)⟩
  refine ⟨fun h => ?_,rf_least r⟩
  obtain ⟨a,ra,s⟩ := strip_total p x y
  obtain ⟨c,rc,t⟩ := strip_total p u v
  have ax := (ev_path p).mpr s
  have cu := (ev_path p).mpr t
  have link := r.2.2.1 (rf_least r (ev_reverse ax)) (r.2.2.1 h (rf_least r cu))
  have eq : a=c := by
    rcases p.split ra with oa|na
    · rcases p.split rc with oc|nc
      · exact (p.pin oa).trans (p.pin oc).symm
      exact (rf_normalize p ab r rc ra nc (r.2.1 link)).symm
    exact rf_normalize p ab r ra rc na link
  subst c
  exact ev_trans ax (ev_reverse cu)

#print axioms rf_standard
#print axioms rf_least
#print axioms rf_standard_of
#print axioms rf_normalize
#print axioms rf_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
