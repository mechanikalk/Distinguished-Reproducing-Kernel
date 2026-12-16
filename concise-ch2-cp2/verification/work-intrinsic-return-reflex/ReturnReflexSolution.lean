import ReturnReflexEquivalence
import ReturnReflexSigned
import ReturnExposureFixed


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

def rf_other (Q : X → X → Prop) (A : X → X → X → X → Prop) (x y : X) :=
  ∃ t, rf_cycle Q A y t ∧ Q x t

/-- Allow aliases of a row and either polarity. Both readings and
    the change of polarity use the very same response family. -/
def rf_solution (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) :=
  DistinctAxis Q e ∧
  ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E O : Y)
    (A : Y → Y → Y → Y → Prop),
    (Bridge Q R G ∨ Bridge Q (rf_other R A) G) ∧ G e E ∧ rf_law R E O ∧ rf_exact R A ∧
    ir_carry G K (rf_value R A E) ∧ ir_carry G L (rf_partner R A E)

theorem rf_flip (g : ev_input Q e o) (r : rf_exact Q A) :
    Equivalent (rf_other Q A) (po_other Q) := by
  obtain ⟨_,st⟩ := ev_forward g
  have p := st.1.spine
  have r := (rf_conditions g).mp r
  intro x y
  constructor
  · rintro ⟨t,c,hit⟩
    exact ⟨o,p.origin,t,(rf_cycle_iff p st.from_contact r).mp c,hit⟩
  rintro ⟨j,z,t,h,hit⟩
  have eq := p.pin z
  subst j
  exact ⟨t,(rf_cycle_iff p st.from_contact r).mpr h,hit⟩

theorem rf_side {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
    {i j : Y} {C : Y → Y → Y → Y → Prop} (g : ev_input R i j) (r : rf_exact R C) :
    Bridge Q (rf_other R C) G ↔ Bridge Q (po_other R) G :=
  ⟨fun h => ⟨h.left,h.right,fun a b => (h.edge a b).trans (rf_flip g r _ _)⟩,
    fun h => ⟨h.left,h.right,fun a b => (h.edge a b).trans (rf_flip g r _ _).symm⟩⟩

theorem rf_solution_iff : rf_solution Q e K L ↔ ev_solution Q e K L := by
  constructor
  · rintro ⟨p,Y,R,G,E,O,A,b,d,h,r,u,v⟩
    have g := (rf_forward h).1
    obtain ⟨k,l⟩ := rf_agrees g r
    exact ⟨p,Y,R,G,E,O,b.imp id (rf_side g r).mp,d,rf_law_iff.mp h,
      fun x y z => (u x y z).trans (k _ _ _),
      fun x y z => (v x y z).trans ((l _ _ _).trans (ev_partner_agrees g _ _ _))⟩
  rintro ⟨p,Y,R,G,E,O,b,d,h,u,v⟩
  have g := (ev_full h).1
  obtain ⟨A,r⟩ := rf_exists g
  obtain ⟨k,l⟩ := rf_agrees g r
  exact ⟨p,Y,R,G,E,O,A,b.imp id (rf_side g r).mpr,d,rf_law_iff.mpr h,r,
    fun x y z => (u x y z).trans (k _ _ _).symm,
    fun x y z => (v x y z).trans ((l _ _ _).trans (ev_partner_agrees g _ _ _)).symm⟩

theorem rf_exist : pj_datum Q ↔ ∃ e K L, rf_solution Q e K L := by
  apply ev_exist.trans
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => rf_solution_iff.symm

theorem rf_selection (q : pj_datum Q) :
    rf_solution Q e K L ↔ DistinctAxis Q e ∧ po_unit_row Q e ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  rf_solution_iff.trans (ev_selection q)

theorem rf_again (h : rf_solution Q e K L) :
    rf_solution (Links K) e K L ∧ rf_solution (Links L) e K L ∧
    (∀ x z, ReadS K x x z ↔ z=e) ∧ (∀ x z, ReadS L x x z ↔ z=e) ∧
    Agree (ReadQ L) (ReadQ K) ∧ Agree (ReadS L) (ReadS K) := by
  obtain ⟨a,b,t⟩ := ev_again (rf_solution_iff.mp h)
  exact ⟨rf_solution_iff.mpr a,rf_solution_iff.mpr b,t⟩

#print axioms rf_other
#print axioms rf_solution
#print axioms rf_flip
#print axioms rf_side
#print axioms rf_solution_iff
#print axioms rf_exist
#print axioms rf_selection
#print axioms rf_again
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
