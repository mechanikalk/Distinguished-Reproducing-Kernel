import ReturnInteriorTrial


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

/-- An observation on either side of the correspondence. Duplicate
    names are permitted away from the reference axis. -/
def it_run (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
    (Bridge Q R G ∨ Bridge Q (po_other R) G) ∧ G e E ∧ it_test R E F O ∧
    ir_carry G K (fj_eval R E F O) ∧ ir_carry G L (sh_table (fj_eval R E F O))

theorem it_run_iff : it_run Q e K L ↔ fj_run Q e K L := by
  constructor
  · rintro ⟨p,Y,R,G,E,F,O,d,g,h,ok⟩
    exact ⟨p,Y,R,G,E,F,O,d,g,it_trial.mp h,ok⟩
  rintro ⟨p,Y,R,G,E,F,O,d,g,h,ok⟩
  exact ⟨p,Y,R,G,E,F,O,d,g,it_trial.mpr h,ok⟩

theorem it_solution : fj_datum Q ↔ ∃ e K L, it_run Q e K L :=
  fj_solution.trans (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => it_run_iff.symm)

theorem it_selection (q : fj_datum Q) :
    it_run Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  it_run_iff.trans (fj_selection q)

theorem it_again (h : it_run Q e K L) :
    fj_datum Q ∧ it_run (Links K) e K L ∧ it_run (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) := by
  obtain ⟨q,k,l,rest⟩ := fj_again (it_run_iff.mp h)
  exact ⟨q,it_run_iff.mpr k,it_run_iff.mpr l,rest⟩

/-- Intrinsic compact tables are exactly the possible first
    answers to the new test starting at their own incidence. -/
theorem it_table : ir_table K ↔ ∃ e L, it_run (Links K) e K L := by
  constructor
  · intro table
    obtain ⟨e,o,M,g,k,_⟩ := gr_table table
    have q : po_datum (Links K) := ⟨e,o,M,g.1⟩
    have eq := po_clean (uf_return.mpr ⟨e,o,M,g⟩)
    obtain ⟨p,u⟩ := (po_units q e).mp ⟨o,M,po_move_return g eq.reverse⟩
    exact ⟨e,Dual (Links K) e false,(it_selection (fj_equiv.mpr q)).mpr
      ⟨p,u,k,fun _ _ _ => Iff.rfl⟩⟩
  rintro ⟨e,L,h⟩
  obtain ⟨q,o,M,g,reply⟩ := po_sound (fj_run_iff.mp (it_run_iff.mp h))
  have j := po_move_return g (uf_links g reply)
  obtain ⟨b,c⟩ := ex_reconstruct (gr_exact.mp j)
  exact ⟨e,o,b,c,((it_selection (fj_equiv.mpr q)).mp h).2.2.1⟩

#print axioms it_run
#print axioms it_run_iff
#print axioms it_solution
#print axioms it_selection
#print axioms it_again
#print axioms it_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
