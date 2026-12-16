import SignedDiagPair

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
open NativeIncidencePlane (Power)

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Compare the two routes through a symmetry using every table label.
    No chart or incidence predicate occurs in this definition. -/
def sd_commutes (K : X → X → X → Prop) (M : X → X → Prop) :=
  ∀ D, Transport K D → ∀ {x u v a b}, M x u → D x v → D u a → M v b →
    ∀ y d, K a y d ↔ K b y d

theorem sd_commute_rows (r : ReturnsAt K e f o) (h : ∀ y d, K a y d ↔ K b y d) :
    SameRow (Links K) a b := by
  intro y
  have eq := datum_links r.datum
  exact (eq _ _).trans ((exists_congr fun z => exists_congr fun _ =>
    and_congr (h y z) Iff.rfl).trans (eq _ _).symm)

/-- Transposed entries agree as soon as their forward readings agree. -/
theorem sd_commute_transpose (r : ReturnsAt K e f o) (h : ∀ d, K x y d ↔ K u v d) :
    ∀ d, K y x d ↔ K v u d := by
  obtain ⟨p,_,_,ag⟩ := geometry r
  obtain ⟨t,_,val,_⟩ := compact_value p x y
  obtain ⟨a,_,first,_⟩ := compact_value p y x
  obtain ⟨b,_,second,_⟩ := compact_value p v u
  have xy := (ag _ _ _).mpr val
  have yx := (ag _ _ _).mpr first
  have vu := (ag _ _ _).mpr second
  have eq := adjoint_unique p (Cycle.flip r xy yx) (Cycle.flip r ((h _).mp xy) vu)
  intro d
  exact ⟨fun yd => ((datum_functional r.datum _ _ _ _ yd yx).trans eq).symm ▸ vu,
    fun vd => ((datum_functional r.datum _ _ _ _ vd vu).trans eq.symm).symm ▸ yx⟩

/-- All simultaneous transports commute on rows with either leg of
    a linked pair. -/
theorem sd_commute_linked (r : ReturnsAt K e f o) (m : LinkedPair K M N) : sd_commutes K M := by
  intro D tr x u v a b xu xv ua vb
  have same : SameRow (Links K) a b := by
    intro y
    obtain ⟨s,sy⟩ := tr.2.1 y
    have cu := (r.coupled_iff D).mpr tr
    have test := cu.2.2 sy xv M N m
    have edge : Links K s u ↔ Links K y b :=
      (m.probe_row xu (fun _ => Iff.rfl)).symm.trans
        (test.trans (m.probe_row vb (fun _ => Iff.rfl)))
    exact (Iff.intro links_swap links_swap).trans
      (((Transport.links tr).edge sy ua).symm.trans (edge.trans (Iff.intro links_swap links_swap)))
  exact fun y d => r.rows.2.2 same (show SameRow (Links K) y y from fun _ => Iff.rfl) d

/-- Commutation of the first leg forces commutation of the second.
    Only the first direction of the comparison is used in the input. -/
theorem sd_commute_other (r : ReturnsAt K e f o) (cm : Covers M) (sym : sd_commutes K M)
    (keep : ∀ {x y u v}, M x u → N y v → ∀ d, K x y d ↔ K u v d) :
    sd_commutes K N := by
  intro D tr x u v a b xu xv ua vb z
  obtain ⟨l,lz⟩ := tr.2.1 z
  obtain ⟨i,il⟩ := cm.2 l
  obtain ⟨j,ij⟩ := tr.1 i
  obtain ⟨k,jk⟩ := cm.1 j
  have zk := sym D tr il ij lz jk
  apply sd_commute_transpose r
  intro t
  exact (tr.2.2 lz ua t).symm.trans ((keep il xu t).symm.trans
    ((tr.2.2 ij xv t).trans ((keep jk vb t).trans (zk b t).symm)))

theorem sd_commute_origin (r : ReturnsAt K e f o) (cn : Covers N)
    (keep : ∀ {x y u v}, M x u → N y v → ∀ d, K x y d ↔ K u v d) (xu : M x u) :
    Origin (Links K) x ↔ Origin (Links K) u := by
  have eq := datum_links r.datum
  have edge {y v} (yv : N y v) : Links K x y ↔ Links K u v :=
    (eq _ _).trans ((exists_congr fun z => exists_congr fun _ =>
      and_congr (keep xu yv z) Iff.rfl).trans (eq _ _).symm)
  constructor
  · intro zero v hit
    obtain ⟨y,yv⟩ := cn.2 v
    exact zero y ((edge yv).mpr hit)
  intro zero y hit
  obtain ⟨v,yv⟩ := cn.1 y
  exact zero v ((edge yv).mp hit)

#print axioms sd_commutes
#print axioms sd_commute_rows
#print axioms sd_commute_transpose
#print axioms sd_commute_linked
#print axioms sd_commute_other
#print axioms sd_commute_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
