import ReturnInducedPull
import ReturnInducedRead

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

/-- Working directly on original labels, restriction commutes both with the
two selected tables and with recovering each one's incidence relation. -/
def idc_inside (R : Y → Y → Prop) (E : Y) (C D : Y → Y → Y → Prop)
    (V : Y → Prop) (u : V E) :=
  let I : Subtype V := ⟨E,u⟩
  let A := idc_table C V
  let B := idc_table D V
  rf_solution (idc_rel R V) I A B ∧
  Equivalent (idc_rel (Links C) V) (Links A) ∧
  Equivalent (idc_rel (Links D) V) (Links B) ∧
  (∀ i j : Subtype V, ∀ z, C i.val j.val z ∨ D i.val j.val z → V z) ∧
  (∀ (Z : Type) (P : Z → Z → Prop) (i j o : Z), cx_frame A I P i j o →
    ∀ z, idc_core P i j o z)

theorem idc_actual (h : rf_law Q e o) (s : Start Q e f o) (gen : ge_exhaustive Q e f o)
    (k : rf_solution R E C D') (v : cx_frame C E P i' j' o')
    (m : gp_axis Q e f P i' j' G) :
    ∃ H, Bridge (Links C) P H ∧ H E i' ∧
      let V := idc_pull P i' j' o' H
      ∃ u : V E, idc_inside R E C D' V u ∧
        ∃ B, Bridge Q (idc_rel (Links C) V) B ∧ B e ⟨E,u⟩ := by
  obtain ⟨H,d,w,c⟩ := gp_present s k v m
  let V := idc_pull P i' j' o' H
  let W := gp_through (gp_grid Q e f P i' j' G) H
  have im := idc_pull_image h s gen v m H
  have u : V E := ⟨_,w,idc_unit _ _ _ _⟩
  have b : Bridge Q (idc_rel (Links C) V) (idc_trace W V) :=
    idc_graph c.1 c.2.2.1 im
  have ee : idc_trace W V e ⟨E,u⟩ := c.2.1
  have j := idc_cut (tn_direct h) c.1 c.2.1 c.2.2.1
    (idc_single s v.2.1 m d w (rf_again k).1.1) c.2.2.2.1 c.2.2.2.2.1 im u
  obtain ⟨a,az⟩ := d.right o'
  have z : W o a := ⟨o',gp_grid_axis s v.2.1 m (gp_zero s v.2.1 m),az⟩
  obtain ⟨l,r⟩ := idc_links s k c b ⟨a,z,(d.origin az).mpr v.2.1.1.spine.origin⟩
  refine ⟨H,d,w,u,⟨idc_either k u j r,l,r,?_,
    idc_iteration (tn_direct h) (cx_direct h s) gen j b ee⟩,_,b,ee⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,p,q⟩ := c
  intro i j z t
  obtain ⟨x,xi⟩ := b.right i
  obtain ⟨y,yj⟩ := b.right j
  apply (im z).mpr
  rcases t with t|t
  · obtain ⟨l,_,a⟩ := (p xi yj z).mp t
    exact ⟨l,a⟩
  obtain ⟨l,_,a⟩ := (q xi yj z).mp t
  exact ⟨l,a⟩

theorem idc_again (a : V E) (k : idc_inside R E C D' V a) :
    let Q := idc_rel R V
    let i : Subtype V := ⟨E,a⟩
    Concise.ContactInput.datum Q ∧
    Concise.ContactInput.datum (idc_rel (Links C) V) ∧
    Concise.ContactInput.datum (idc_rel (Links D') V) ∧
    Agree (idc_table C V) (Dual Q i true) ∧ Agree (idc_table D' V) (Dual Q i false) := by
  obtain ⟨l,r,_⟩ := rf_again k.1
  exact ⟨idc_input k.1,idc_input (idc_same l (fun x y => (k.2.1 x y).symm)),
    idc_input (idc_same r (fun x y => (k.2.2.1 x y).symm)),(sgl_equation.mp k.1).2⟩

#print axioms idc_inside
#print axioms idc_actual
#print axioms idc_again
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
