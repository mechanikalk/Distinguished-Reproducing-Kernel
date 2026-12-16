import ReturnForcedFiniteConflict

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

variable {L : X → X → X → Prop} {B : X → Prop} {S : X → Prop}
open NativeIncidencePlane (Numeral)

/-- Containment of one cell in a finite batch of rows suffices.
    Other cells can initially have arbitrarily many outputs. -/
theorem fj_finite (h : kp_answer Q e o L) (s : X) (fs : Batch S)
    (cover : ∀ z, L o s z → ∃ t, S t ∧ SameRow Q z t) : dg_base Q e o := by
  obtain ⟨keep,v⟩ := kp_input h
  obtain ⟨a,f,c,w,g⟩ := kp_reply keep
  obtain ⟨rfl,rfl⟩ := kp_mark w
  have ab : Abelian (Links (kp_seed Q a c)) a f := by
    apply fj_ratio_abelian g s fs
    intro z hz
    obtain ⟨t,st,same⟩ := cover z hz
    exact ⟨t,st,fun y => (v z y).symm.trans ((same y).trans (v t y))⟩
  have d := g.tests_iff.mp (g.recognized_iff.mpr ab)
  exact dg_start.mpr ⟨f,dual_tests_start.mp (move_tests d v.reverse)⟩

/-- A single finite next state containing the origin gives the unit
    and the full comparison law. No storage law is used here. -/
theorem fj_from_stage (h : kp_answer Q e o L) (so : S o)
    {T : X → Prop} (ft : Batch T) (step : ∀ x, Growth.Step L S x → T x) :
    dg_base Q e o ∧ WholeComparison L := by
  have d := fj_finite h o ft (fun z hz =>
    ⟨z,step z (.inr ⟨o,o,so,so,hz⟩),fun _ => Iff.rfl⟩)
  exact ⟨d,(kp_every_accepted d h.1).2.1⟩

/-- The finite growth condition alone supplies the common contact
    required in the earlier retention test. -/
theorem fj_keep (h : kp_answer Q e o L)
    (growth : ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger L S T) :
    po_keep Q e o L := by
  obtain ⟨T,ft,step,_⟩ := growth _ (Release.single o) ⟨o,rfl⟩
  obtain ⟨_,whole⟩ := fj_from_stage h (S:=fun x => x=o) rfl ft step
  obtain ⟨a,_,_,r⟩ := comparison_one.mp whole
  exact po_keep_iff.mpr ⟨h.1,kp_seen h,⟨a,(dg_read r).1 o⟩,growth⟩

/-- Only batches containing the old mark and one variable point are
    needed. The sample at the origin already forces the comparison. -/
theorem fj_two (h : kp_answer Q e o L)
    (grow : ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T) : po_keep Q e o L := by
  obtain ⟨_,ft,step,_⟩ := grow o
  obtain ⟨_,whole⟩ := fj_from_stage h (S:=fun x => x=e ∨ x=o) (.inr rfl) ft step
  obtain ⟨a,_,_,r⟩ := comparison_one.mp whole
  have row : ConstantRow L o e := fun y => h.2.1 _ _ _ (.inr ⟨rfl,rfl⟩)
  have ae := ((datum_sound r.datum).constant _ row).2
  subst a
  exact fj_keep h ((cl_two_iff r r.spine.unit).mp grow)

#print axioms fj_finite
#print axioms fj_from_stage
#print axioms fj_keep
#print axioms fj_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

