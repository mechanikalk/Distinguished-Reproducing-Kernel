import ReturnSingleLiteral
import ReturnCubicGapTransfer

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

variable {L : X → X → X → Prop} {C J' : Y → Y → Y → Prop}

/-- The intrinsic doubling observation. No reference, sign, scalar or motion
is given in the input. The sign used below denotes the compact output. -/
def raw_double (Q : X → X → Prop) :=
  ∃ e o M, sgl_frame Q e o M ∧ cb_target (Dual Q e true) e

/-- For any admissible marking, use only that marking to test the observation.
The result is independent of the particular marking. -/
theorem raw_double_at (h : rf_solution Q e K L) :
    raw_double Q ↔ cb_target K e := by
  obtain ⟨⟨ok,o,N,fr⟩,_⟩ := sgl_equation.mp h
  have fixed (a u : X) (V : X → X → Prop) (f : sgl_frame Q a u V) :
      cb_target (Dual Q a true) a ↔ cb_target K e := by
    have j : rf_solution Q a (Dual Q a true) (Dual Q a false) :=
      sgl_equation.mpr ⟨⟨ok,u,V,f⟩,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
    exact cb_target_iff j h ⟨Eq,(tn_incidence j h).mpr (.inl (bridge_identity Q))⟩
  constructor
  · rintro ⟨a,u,V,f,hit⟩
    exact (fixed a u V f).mp hit
  exact fun hit => ⟨e,o,N,fr,(fixed e o N fr).mpr hit⟩

/-- No relation carrying the bare incidences, even with either polarity
and no restrictions on which points correspond, can change this test. -/
theorem raw_double_map (h : Concise.ContactInput.datum Q) (j : Concise.ContactInput.datum R)
    (b : Bridge Q R F ∨ Bridge Q (po_other R) F) :
    raw_double Q ↔ raw_double R := by
  obtain ⟨_,_,p⟩ := sgl_solution.mp h
  obtain ⟨_,_,q⟩ := sgl_solution.mp j
  exact (raw_double_at p).trans ((cb_target_iff p q ⟨F,(tn_incidence p q).mpr b⟩).trans
    (raw_double_at q).symm)

/-- All four choices of signs inherit the same obstruction. -/
theorem raw_double_faces (h : rf_solution Q e K L) :
    (raw_double (Links K) ↔ raw_double Q) ∧
    (raw_double (Links L) ↔ raw_double Q) :=
  ⟨(raw_double_at (rf_again h).1).trans (raw_double_at h).symm,
    (raw_double_at (rf_again h).2.1).trans (raw_double_at h).symm⟩

theorem raw_conflict (h : rf_solution Q e K L) (j : rf_solution R E C J')
    (miss : ¬ cb_target K e) (hit : cb_target C E) :
    ¬ ∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G := by
  rintro ⟨G,g⟩
  exact miss ((cb_target_iff h j ⟨G,(tn_incidence h j).mpr g⟩).mpr hit)

#print axioms raw_double
#print axioms raw_double_at
#print axioms raw_double_map
#print axioms raw_double_faces
#print axioms raw_conflict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
