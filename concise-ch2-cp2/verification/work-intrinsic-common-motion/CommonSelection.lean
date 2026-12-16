import CommonShared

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

namespace Common
open EdgeTest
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

/- The two signed tables now live on X itself, with the same
   incidence and the same marks. Only the compact sign is whole. -/
theorem select (K : X → X → X → Prop) (p : DatumTest K e f o) :
    let Q := Links K
    Flow.ClosedTable K ∧ WholeComparison K ∧
    (∀ x y, AxisValue Q e (K x y)) ∧ Agree K (Dual Q e true) ∧
    IntrinsicChart K e f o ∧ PointLogic K ∧ CentreRoots K ∧
    (∀ D, Corresponds D K K → D f f →
      (∀ x y, D x y → SameRow Q x y) ∨ (∀ x y, D x y → Twin Q e f x y)) ∧
    Agree K (Shared K e) ∧ DatumTest (Shared K e) e f o ∧
    (∀ U, Script Q e U → Agree K (Redo K e U) ∧ DatumTest (Redo K e U) e f o) ∧
    (∀ (Y : Type) (L : Y → Y → Y → Prop) (j k t : Y), DatumTest L j k t →
      ∃ G : X → Y → Prop, (∀ x, ∃ u, G x u) ∧ (∀ u, ∃ x, G x u) ∧
        ∀ x y z a b c, G x a → G y b → G z c → (K x y z ↔ L a b c)) ∧
    ∃ i, Basis.Full Q e f i ∧ RealizesKernel Q e f i K ∧
      Agree K (CrossDual Q e f true) ∧
      (∀ sign, let S := CrossDual Q e f sign
        Flow.ClosedTable S ∧ Equivalent Q (TableEdges S) ∧
          (Pole S ↔ sign=false) ∧ (WholeComparison S ↔ sign=true)) ∧
      (∀ x y z, (CrossAdd Q e f x y z ↔ Plus Q e f x y z) ∧
        (CrossMul Q e f x y z ↔ Times Q e f x y z)) ∧
      (∀ sign x y z,
        (CrossQuadrance Q e f sign x y z ↔ NativeIncidenceDiagram.Quadrance Q e f sign x y z) ∧
        (CrossSpread Q e f sign x y z ↔ NativeIncidenceDiagram.Spread Q e f sign x y z)) := by
  intro Q
  obtain ⟨r,_,_,back⟩ := (Common.criterion K).mp p
  have c := (solution.mp p).1
  obtain ⟨closed,whole⟩ := (Common.original K).mp ⟨_,_,_,p⟩
  obtain ⟨value,graph,_,_,_,_,chart,logic,_,roots,_⟩ :=
    ActionFrame.select_relation K (Driven.active (Driven.solution_iff.mpr c))
  obtain ⟨i,b⟩ := Common.full p
  have h := b.intrinsic.inputs
  have sw := full_sweep b
  have result : RealizesKernel Q e f i K :=
    ⟨h,fun x y z => (graph x y z).trans ((panel_of_three h).dual_iff true x y z)⟩
  have cross : Agree K (CrossDual Q e f true) :=
    fun x y z => (graph x y z).trans (cross_dual_iff h sw).symm
  exact ⟨closed,whole,value,graph,chart,logic,roots,fun _ d df => actions r p.1 d df,
    shared_agree p,(Common.again p).1,
    fun U s => ⟨back U s,Common.along p (back U s)⟩,
    fun _ _ _ _ _ q => unique_comparisons c (solution.mp q).1,
    i,b,result,cross,cross_signed b,
    fun _ _ _ => ⟨cross_add_iff h sw,cross_mul_iff h sw⟩,
    fun _ _ _ _ => ⟨cross_quadrance_iff h sw,cross_spread_iff h sw⟩⟩

theorem existence :
    (∃ (X : Type) (K : X → X → X → Prop) (e f o : X), DatumTest K e f o) ↔
    (∃ (Y : Type) (T : Y → Y → Y → Prop), Flow.ClosedTable T ∧ WholeComparison T) :=
  exists_congr fun _ => exists_congr fun K => Common.original K

theorem obstruction (p : DatumTest K e f o) (v : Nat → Bool) :
    (∀ n, v n=false) ∨ ¬ (∀ n, v n=false) :=
  ActionFrame.consequence (Driven.active (Driven.solution_iff.mpr (solution.mp p).1)) v

#print axioms select
#print axioms existence
#print axioms obstruction

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
