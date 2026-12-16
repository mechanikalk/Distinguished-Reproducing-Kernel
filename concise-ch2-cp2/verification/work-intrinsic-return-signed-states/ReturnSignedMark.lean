import ReturnSignedLive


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
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Every mark is a product with the unit. In the opposite direction
    the product of two marks is a mark. Taking the residual twice shows
    that closing both inputs preserves every upper comparison. -/
theorem sd_mark_idem (h : rf_law Q e o) (s : Start Q e f o)
    (bound : lub_upper Q e f (Projective.Mark Q e) b) :
    ∀ x, pm_mul Q e f o (mc_hull Q e f (Projective.Mark Q e))
      (mc_hull Q e f (Projective.Mark Q e)) x ↔ mc_hull Q e f (Projective.Mark Q e) x := by
  have p := s.1.spine
  have fixed : ∀ i, Projective.Mark Q e i → Adjoint Q e f i i :=
    fun _ mi => mark_fixed p mi
  have zero : Projective.Mark Q e o := Projective.Mark.zero p.origin
  intro x
  constructor
  · intro prod
    refine ⟨prod.1,?_⟩
    intro t top
    refine prod.2 t ⟨top.1,?_⟩
    rintro z ⟨a,c,ua,oa,uc,oc,ac⟩
    refine (pm_residual h s fixed zero oc top.1).mpr ?_ a z ua oa ac
    intro i w mi oi ic
    refine (pm_residual h s fixed zero oi top.1).mpr ?_ c w uc oc (cx_ab s ic)
    exact fun _ _ mj _ ji => top.2 _ (mark_mul p mj mi ji)
  intro ux
  have u := (sd_mark_freeze s bound).1
  have one := mc_in (adjoint_unit p) (hr_unit s)
  exact pm_sub (fun _ a => a) (fun _ le => mc_down s u.1 one le) x
    ((pm_one h s u).mpr ux)

/-- The mark closure contains the unit and the doubled unit.
    The latter lies strictly above the principal unit state. -/
theorem sd_mark_bigger (s : Start Q e f o) :
    mc_hull Q e f (Projective.Mark Q e) e ∧
      (∃ d, Plus Q e f e e d ∧ mc_hull Q e f (Projective.Mark Q e) d ∧
        ¬ mc_point Q e f e d) ∧
      ¬ (∀ x, mc_hull Q e f (Projective.Mark Q e) x ↔ mc_point Q e f e x) := by
  have p := s.1.spine
  have fe := adjoint_unit p
  obtain ⟨d,ee⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin fe.1 fe.1
  have md := mark_add p (hr_unit s) (hr_unit s) ee
  have hd := mc_in (mark_fixed p md) md
  have no : ¬ mc_point Q e f e d := lub_absurd s (hr_raise s ee)
  exact ⟨mc_in fe (hr_unit s),⟨d,ee,hd,no⟩,fun eq => no ((eq d).mp hd)⟩

/-- Testing only multiplicatively idempotent states which contain the
    unit already excludes a common upper bound on the unit marks. -/
theorem sd_idem_bound (h : rf_law Q e o) (s : Start Q e f o)
    (test : ∀ U, mc_pos Q e f o U → (∀ x, pm_mul Q e f o U U x ↔ U x) →
      U e → ∀ x, U x ↔ mc_point Q e f e x) : hr_unbounded Q e f := by
  intro b fb high
  have bound : lub_upper Q e f (Projective.Mark Q e) b := ⟨fb,high⟩
  obtain ⟨one,_,no⟩ := sd_mark_bigger s
  exact no (test _ (sd_mark_freeze s bound).1 (sd_mark_idem h s bound) one)

#print axioms sd_mark_idem
#print axioms sd_mark_bigger
#print axioms sd_idem_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
