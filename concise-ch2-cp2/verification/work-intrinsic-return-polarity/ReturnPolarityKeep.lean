import ReturnPolarityTrial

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

/-- One partial table is extended, retaining every answer and
    introducing no new incidences. At the silent cell the labels
    need only share a single contact. No metric is specified. -/
def po_keep (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) :=
  kp_answer Q e o L ∧ (∃ a, ∀ z, L o o z → Q a z) ∧
  ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger L S T

theorem po_consistency (h : kp_answer Q e o L) (hit : ∃ a, ∀ z, L o o z → Q a z) :
    dg_base Q e o := by
  obtain ⟨a,test⟩ := hit
  obtain ⟨keep,v⟩ := kp_input h
  obtain ⟨i,f,c,w,g⟩ := kp_reply keep
  obtain ⟨rfl,rfl⟩ := kp_mark w
  have ab : Abelian (Links (kp_seed Q i c)) i f := by
    apply g.recognized_iff.mp
    exact ⟨a,i,(v a i).mp (test i (g.unit c)),⟨c,c,g.unit c⟩,
      fun z same => (v a z).mp (test z ((same c c).mp (g.unit c)))⟩
  have d := g.tests_iff.mp (g.recognized_iff.mpr ab)
  exact dg_start.mpr ⟨f,dual_tests_start.mp (move_tests d v.reverse)⟩

/-- The two tests are equivalent for this very reply, including
    when it is initially allowed to have several answers per cell. -/
theorem po_keep_iff : po_keep Q e o L ↔ po_trial Q e o L := by
  constructor
  · rintro ⟨h,hit,grow⟩
    have d := po_consistency h hit
    have w := (kp_every_accepted d h.1).2.1
    obtain ⟨a,_,_,r⟩ := comparison_one.mp w
    exact ⟨h.1,kp_seen h,⟨a,(dg_read r).1 o⟩,grow⟩
  intro t
  obtain ⟨_,⟨M,g⟩,r⟩ := po_trial_return t
  obtain ⟨m,v,⟨u,w⟩,grow⟩ := t
  have b := kp_one_meter.mpr ⟨L,u,m,v,w⟩
  have k := (kp_every_accepted b m).1
  obtain ⟨a,_,ae⟩ := (ex_projections (gr_exact.mp g)).2.2.2.2.2
  obtain ⟨f,st⟩ := dg_start.mp b
  have p := (uf_test g).mp r
  refine ⟨k,⟨a,?_⟩,grow⟩
  intro z oz
  have eq := datum_functional (sx_dual st).1.datum _ _ _ _
    ((p.1 _ _ _).mp oz) ((p.1 _ _ _).mp (k.2.1 o o e (.inr ⟨rfl,rfl⟩)))
  exact eq.symm ▸ ae

theorem po_keep_exact : (∃ L, po_keep Q e o L) ↔ Thin Q ∧ ∃ M, gr_return Q e o M :=
  (exists_congr fun _ => po_keep_iff).trans po_trial_iff

#print axioms po_keep
#print axioms po_consistency
#print axioms po_keep_iff
#print axioms po_keep_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
