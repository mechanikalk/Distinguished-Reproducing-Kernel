import ReturnFibreProgress
import ReturnFibreSimultaneous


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

/-- Exact evaluations preserve each individual optimal split. The
    auxiliary mark for the second coordinate is allowed to change. -/
theorem fr_transfer (r : ReturnsAt K e f o) (s : ReturnsAt L e b o)
    (eq : Agree K L) (nx : x≠o) :
    fr_peak K e f o x y ↔ fr_peak L e b o x y := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨p',anc',ab',ag'⟩ := geometry s
  have g : Equivalent (Links K) (Links L) := fun x y => or_congr (eq.edges x y) (eq.edges y x)
  have read : Agree (ReadS K) (ReadS L) := fun u v h =>
    ((read_both p anc ab true ag).2 u v h).trans ((g.spread e true u v h).trans
      ((read_both p' anc' ab' true ag').2 u v h).symm)
  obtain ⟨t,ot,_⟩ := fr_read r o x
  apply ((fr_peak_iff r).trans (fr_optimum r nx ot)).trans
  apply Iff.trans _ ((fr_peak_iff s).trans (fr_optimum s nx ((read _ _ _).mp ot))).symm
  refine exists_congr fun h => and_congr (read _ _ _) (and_congr (read _ _ _) ?_)
  exact (p.incidence.projective_times p.moves h h t).symm.trans
    ((g.times e h h t).trans (p'.incidence.projective_times p'.moves h h t))

/-- Along every finite sequence of replies the same incidence rows and
    the same optimal intermediates remain available for future steps. -/
theorem fr_invariant (r : ReturnsAt K e f o) (path : dg_run K L) :
    Agree K L ∧ ∃ b, ReturnsAt L e b o ∧
      (fr_progress K e f o ↔ fr_progress L e b o) ∧
      ∀ x y, x≠o → (fr_peak K e f o x y ↔ fr_peak L e b o x y) := by
  obtain ⟨eq,w,_⟩ := dg_progress (datum_full r.datum) path
  obtain ⟨u,b,z,s⟩ := comparison_one.mp w
  have row : ∀ x, L o x e := fun x => (eq _ _ _).mp (r.1.1 x)
  obtain ⟨rfl,rfl⟩ := (datum_sound s.datum).constant e (x:=o) row
  refine ⟨eq,b,s,?_,fun _ _ nx => fr_transfer r s eq nx⟩
  apply (fr_progress_iff r).trans
  apply Iff.trans _ (fr_progress_iff s).symm
  exact exists_congr fun x => exists_congr fun y => exists_congr fun a =>
    exists_congr fun c => and_congr (eq x y a) (and_congr (eq y x c) Iff.rfl)

/-- Return on Q can be tested using only the quadrance comparison
    on the table reconstructed at the original marks. -/
theorem fr_marked :
    Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o ↔
      dg_base Q e o ∧ ∃ f, Start Q e f o ∧
        ∀ x, x≠o → ∀ a b, ∃ y, fr_peak (Dual Q e true) e f o x y ∧ y≠a ∧ y≠b := by
  apply ca_marked.trans
  constructor
  · rintro ⟨base,h⟩
    obtain ⟨f,st⟩ := dg_start.mp base
    have r := (sx_dual st).1
    exact ⟨base,f,st,(fr_local r).mp ((ca_datum r).mpr h)⟩
  rintro ⟨base,f,st,h⟩
  have r := (sx_dual st).1
  exact ⟨base,(ca_datum r).mp ((fr_local r).mpr h)⟩

#print axioms fr_transfer
#print axioms fr_invariant
#print axioms fr_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
