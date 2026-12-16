import EdgeIterate

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- Both signed comparisons have the same incidence basis. The compact
   sign is picked out by the whole-comparison test on the rebuilt pair. -/
theorem select (K : X → X → X → Prop) (feed : EdgeDatum K e f o) :
    let Q := Links K
    let R := FlagPlane Q e f
    let T := Table K (Flag.point (Q:=Q) (e:=e) (f:=f))
    (∃ D x y a b, D x y ∧ ∀ L, Agree K L → Corresponds D L L ∧ L x a b ∧ ¬ L y a b) ∧
    Transport K (ReflectsAt K e f) ∧ ReflectsAt K e f e f ∧
    (∀ x y, (∃ z, ReflectsAt K e f x z ∧ ReflectsAt K e f z y) ↔ SameRow Q x y) ∧
    (∀ D, Corresponds D K K →
      (∀ {x y}, Radial Q e x → D x y → x=y) ∨
      (∀ {x y}, Radial Q e x → D x y → Adjoint Q e f x y)) ∧
    (∀ x y, AxisValue Q e (K x y)) ∧ Agree K (Dual Q e true) ∧
    WholeComparison K ∧ IntrinsicChart K e f o ∧ PointLogic K ∧ CentreRoots K ∧
    (∀ U, Script Q e U → Agree K (Redo K e U) ∧ EdgeDatum (Redo K e U) e f o) ∧
    (∀ (Y : Type) (L : Y → Y → Y → Prop) (j k t : Y), EdgeDatum L j k t →
      ∃ G : X → Y → Prop, (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧
        ∀ x y z a b c, G x a → G y b → G z c → (K x y z ↔ L a b c)) ∧
    Flow.ClosedTable T ∧ WholeComparison T ∧
    ∃ a b i, Basis.Full R a b i ∧ RealizesKernel R a b i T ∧
      Agree T (CrossDual R a b true) ∧
      (∀ sign, let S := CrossDual R a b sign
        Flow.ClosedTable S ∧ Equivalent R (TableEdges S) ∧
          (Pole S ↔ sign=false) ∧ (WholeComparison S ↔ sign=true)) ∧
      (∀ x y z, (CrossAdd R a b x y z ↔ Plus R a b x y z) ∧
        (CrossMul R a b x y z ↔ Times R a b x y z)) ∧
      (∀ sign x y z,
        (CrossQuadrance R a b sign x y z ↔ NativeIncidenceDiagram.Quadrance R a b sign x y z) ∧
        (CrossSpread R a b sign x y z ↔ NativeIncidenceDiagram.Spread R a b sign x y z)) := by
  intro Q R T
  have p := persistence.mp feed
  obtain ⟨tr,ef,_,_,sq⟩ := exchange feed
  have c := Driven.complete p
  obtain ⟨value,graph,_,_,_,whole,chart,logic,_,roots,_⟩ :=
    ActionFrame.select_relation K (Driven.active p)
  obtain ⟨_,_,closed,w,a,b,i,full,g⟩ := ContactsTest.reproduce c
  have h := g.1
  have sw := full_sweep full
  have cross : Agree T (CrossDual R a b true) :=
    fun x y z => (g.2 x y z).trans (((panel_of_three h).dual_iff true x y z).symm.trans
      (cross_dual_iff h sw).symm)
  exact ⟨uniform_motion feed,tr,ef,sq,fun _ d => EdgeTest.axis_action ((EdgeTest.criterion K).mp feed).1 p.1 d,value,graph,whole,chart,logic,roots,
    fun _ s => ⟨((EdgeTest.criterion K).mp feed).2.2 _ s,(EdgeTest.step feed s).2.1⟩,
    fun _ _ _ _ _ q => unique_comparisons c (Driven.complete (persistence.mp q)),
    closed,w,a,b,i,full,g,cross,cross_signed full,
    fun _ _ _ => ⟨cross_add_iff h sw,cross_mul_iff h sw⟩,
    fun _ _ _ _ => ⟨cross_quadrance_iff h sw,cross_spread_iff h sw⟩⟩

theorem edge_solution : EdgeDatum K e f o ↔ Conditions K e f o :=
  persistence.trans Driven.solution_iff

theorem original (K : X → X → X → Prop) :
    (∃ e f o, EdgeDatum K e f o ∧ Readings.MovesFrame (Links K) e f) ↔
    Flow.ClosedTable K ∧ WholeComparison K := by
  apply Iff.trans _ (original_iff K)
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr edge_solution Iff.rfl

theorem existence :
    (∃ (X : Type) (K : X → X → X → Prop) (e f o : X), EdgeDatum K e f o) ↔
    (∃ (Y : Type) (T : Y → Y → Y → Prop), Flow.ClosedTable T ∧ WholeComparison T) := by
  apply Iff.trans _ ContactsTest.existence_iff
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => edge_solution

theorem obstruction (p : EdgeDatum K e f o) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) :=
  Driven.obstruction (feedback.mp p) v

#print axioms select
#print axioms edge_solution
#print axioms original
#print axioms existence
#print axioms obstruction

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
