import ReturnInducedPoles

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

def idc_pull (P : Z → Z → Prop) (i j u : Z) (H : Y → Z → Prop) (y : Y) :=
  ∃ z, H y z ∧ idc_core P i j u z

theorem idc_single (s : Start Q e f o) (t : Start P i' j' o')
    (m : gp_axis Q e f P i' j' G) (d : Bridge (Links C) P H) (ee : H E i')
    (a : DistinctAxis (Links C) E) (r : Radial Q e x)
    (b : gp_through (gp_grid Q e f P i' j' G) H x x')
    (c : gp_through (gp_grid Q e f P i' j' G) H x y') : x'=y' := by
  obtain ⟨u,l,hu⟩ := b
  obtain ⟨v,j,hv⟩ := c
  have w := gp_grid_left s t m l r
  have eq := gp_single m w (gp_grid_left s t m j r)
  subst v
  exact a (ir_carry_push_radial a d.flip ee hv (gp_right m w)) (d.flip.same_row hu hv)

theorem idc_pull_image (h : rf_law Q e o) (s : Start Q e f o) (gen : ge_exhaustive Q e f o)
    (u : cx_frame C E P i' j' o') (m : gp_axis Q e f P i' j' G) (H : Y → Z → Prop) (y : Y) :
    idc_pull P i' j' o' H y ↔ ∃ x, gp_through (gp_grid Q e f P i' j' G) H x y := by
  constructor
  · rintro ⟨z,yz,all⟩
    obtain ⟨x,b⟩ := (idc_image h s u.2.1 gen m z).mpr all
    exact ⟨x,z,b,yz⟩
  rintro ⟨x,z,b,yz⟩
  exact ⟨z,yz,(idc_image h s u.2.1 gen m z).mp ⟨x,b⟩⟩

theorem idc_either (k : rf_solution R E C D') (unit : V E)
    (j : rf_solution (idc_rel (Links C) V) ⟨E,unit⟩ (idc_table C V) (idc_table D' V))
    (l : Equivalent (idc_rel (Links D') V) (Links (idc_table D' V))) :
    rf_solution (idc_rel R V) ⟨E,unit⟩ (idc_table C V) (idc_table D' V) := by
  rcases (po_outputs (ev_solution_iff.mp (rf_solution_iff.mp k))).2.2 with ⟨a,_⟩|⟨a,_⟩
  · exact idc_same j (fun x y => (a x.val y.val).symm)
  exact idc_same (rf_again j).2.1 (fun x y => (l x y).symm.trans (a x.val y.val).symm)

#print axioms idc_pull
#print axioms idc_single
#print axioms idc_pull_image
#print axioms idc_either
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
