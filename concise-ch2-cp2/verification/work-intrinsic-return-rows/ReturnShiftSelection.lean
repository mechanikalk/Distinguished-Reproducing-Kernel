import ReturnShiftCycle
import ReturnShiftOnce
import ReturnCutBall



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


variable {L A B : X → X → X → Prop}


/-- Joint selection from one table. In the last test only labels of
    the unit diagonal have to survive the independent reading. -/
theorem sh_joint : Partners K L e f o ↔
    ProbeFrame K e f o ∧ OrbitSeparated K e ∧ PathEquation K e f o (K e e) ∧
    (∀ t, K e e t → JointRead K e f o e e t) ∧ Agree L (sh_table K) := by
  constructor
  · intro du
    have r := datum_returns_at du.1
    obtain ⟨a,b,c,d⟩ := sh_once.mp r
    exact ⟨a,b,c,d,(sh_choose r).mp du⟩
  rintro ⟨a,b,c,d,g⟩
  exact (sh_choose (sh_once.mpr ⟨a,b,c,d⟩)).mpr g

/-- The reciprocal kernel, both signed laws, and the common unit in all
    full replies are consequences of the single comparison. The two
    degrees are tested at an interior point, independently. -/
theorem sh_select (w : WholeComparison K) :
    let Q := Links K
    let L := sh_table K
    ∃ e f o, ReturnsAt K e f o ∧ Partners K L e f o ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table L) K ∧ ¬ Agree K L ∧
      ∃ x a t d z, UnitInterior Q x ∧ UnitInterior Q a ∧ x≠o ∧
        IntrinsicSum Q x a o ∧ Projective.form Q e true x x t ∧
        K x x d ∧ L a x z ∧ Times Q e f d z e ∧
        ∀ m n : Nat, (Power Q e f t m d ∧
          ∃ u, Power Q e f t n u ∧ Times Q e f u z e) ↔ (m=3 ∧ n=3) := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  obtain ⟨_,_,_,k⟩ := geometry r
  have du := sh_partner r
  exact ⟨e,f,o,r,du,k,sh_exact r,dg_uniform_iff r,sh_reverse du,du.separate,
    kc_ball (sh_derive r).1⟩

/-- At fixed incidence and unit one can generate the first table from
    the base and then the second from the first alone. -/
theorem sh_base (base : dg_base Q e o) :
    ∃ K f, Equivalent Q (KernelEdges K) ∧ WholeComparison K ∧
      Partners K (sh_table K) e f o ∧ Agree (sh_table (sh_table K)) K ∧
      ∀ A B i j, Equivalent Q (KernelEdges A) → Partners A B e i j →
        j=o ∧ Agree A K ∧ Agree B (sh_table K) := by
  obtain ⟨f,st⟩ := dg_start.mp base
  have r := (sx_dual st).1
  have eq := (sx_table st).2
  have du := sh_partner r
  refine ⟨_,f,eq,datum_full r.datum,du,(sh_involution r).1,?_⟩
  intro A B i j g other
  have h : Equivalent (KernelEdges A) (KernelEdges (Dual Q e true)) :=
    fun x y => (g x y).symm.trans (eq x y)
  exact ⟨du.1.spine.pin ((h.origin _).mp other.1.spine.origin),other.unique du h⟩

theorem sh_record (r : ReturnsAt K e f o) (n : Nat) :
    let L := sh_table K
    fold_record K n (Partners K L e f o ∧ Agree (sh_table L) K ∧ ¬ Agree K L ∧
      (∀ D, Corresponds D K K ↔ Corresponds D L L) ∧
      (∀ A, Partners K A e f o ↔ Agree A L) ∧
      (∀ a, dg_uniform K a ↔ a=e) ∧ IntrinsicChart K e f o ∧ PointLogic K) := by
  have du := sh_partner r
  exact fold_write r n _ ⟨du,sh_reverse du,du.separate,fun _ => sh_symmetry du,
    fun _ => sh_choose r,dg_uniform_iff r,r.source.intrinsic_chart,r.source.point_logic⟩

#print axioms sh_joint
#print axioms sh_select
#print axioms sh_base
#print axioms sh_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
