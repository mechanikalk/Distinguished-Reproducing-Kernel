import ReturnInducedChart
import ReturnInducedEvent
import ReturnGridHistory
import ReturnGridSides
import ReturnRawSeparation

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

open Concise.FiniteGrid

theorem idc_no_pattern (h : rf_law Q e o) (s : Start Q e f o)
    (gen : ge_exhaustive Q e f o) : ¬ test Q := by
  obtain ⟨_,_,_,_,_,_,_,j,_,miss⟩ := small_history
  obtain ⟨T,m⟩ := gp_exists h s j.2.1 j.2.2.1 gen
  exact fun yes => miss (Concise.FiniteGrid.transfer
    (gp_grid_total s j.2.2.1 m) (gp_grid_edge s j.2.2.1 m) yes)

theorem idc_no_inner (h : rf_law Q e o) (s : Start Q e f o) (gen : ge_exhaustive Q e f o)
    (no : ¬ cb_cube Q e f) (u : V E)
    {T : X → Subtype V → Prop} (inside : idc_inside R E C D' V u) (b : Bridge Q (idc_rel (Links C) V) T) :
    (¬ test (idc_rel R V)) ∧ ¬ raw_double (idc_rel R V) := by
  have w : Bridge Q (Links (idc_table C V)) T :=
    ⟨b.left,b.right,fun p q => (b.edge p q).trans (inside.2.1 _ _)⟩
  have v := tn_direct h
  have l : Bridge (Links (Dual Q e true)) (Links (idc_table C V)) T :=
    ⟨w.left,w.right,fun p q => ((sx_dual s).2.1 _ _).symm.trans (w.edge p q)⟩
  have miss := idc_no_pattern h s gen
  exact ⟨fun a => miss (Concise.FiniteGrid.transfer w.flip.left (fun i j => w.flip.edge i j)
      ((sides inside.1).1.mp a)),
    fun a => no ((cb_image_start s).mp ((cb_target_iff v inside.1 ⟨_,l⟩).mpr
      ((raw_double_at inside.1).mp a)))⟩

/-- One common plane for every solution, on its own labels and with
its own intrinsic incidences. No outside plane is assumed. -/
theorem idc_universal :
    ∃ (X : Type) (Q : X → X → Prop) (e : X),
      Concise.ContactInput.datum Q ∧ (¬ test Q) ∧
      ∀ (Y : Type) (R : Y → Y → Prop) (E : Y) C D, rf_solution R E C D →
        ∀ (Z : Type) (P : Z → Z → Prop) (i j z : Z), cx_frame C E P i j z →
          ∃ H, Bridge (Links C) P H ∧ H E i ∧
            let V := idc_pull P i j z H
            ∃ u : V E, idc_inside R E C D V u ∧
              Concise.ContactInput.datum (idc_rel R V) ∧
              (¬ test (idc_rel R V)) ∧ (¬ raw_double (idc_rel R V)) ∧
              ∃ G, Bridge Q (idc_rel (Links C) V) G ∧ G e ⟨E,u⟩ := by
  obtain ⟨X,Q,e,f,o,h,s,gen,no⟩ := ge_first
  refine ⟨X,Q,e,idc_input (tn_direct h),idc_no_pattern h s gen,?_⟩
  intro Y R E C D k Z P i j z v
  obtain ⟨G,m⟩ := gp_exists h s v.1 v.2.1 gen
  obtain ⟨H,d,w,u,a,B,b,p⟩ := idc_actual h s gen k v m
  have bad := idc_no_inner h s gen no u a b
  exact ⟨_,d,w,u,a,idc_input a.1,bad.1,bad.2,_,b,p⟩

theorem idc_return (h : Concise.ContactInput.datum Q) :
    ∃ (e : X) (K L : X → X → X → Prop) (U : X → Prop) (a : U e), rf_solution Q e K L ∧ idc_inside Q e K L U a ∧
      Concise.ContactInput.datum (idc_rel Q U) ∧
      Concise.ContactInput.datum (idc_rel (Links K) U) ∧
      Concise.ContactInput.datum (idc_rel (Links L) U) ∧
      (¬ test (idc_rel Q U)) ∧ (¬ raw_double (idc_rel Q U)) ∧
      ∀ sign, Agree (idc_table (Dual Q e sign) U) (Dual (idc_rel Q U) ⟨e,a⟩ sign) := by
  obtain ⟨e,K,k⟩ := sgl_solution.mp h
  obtain ⟨Y,R,E,F,O,v⟩ := cx_source k
  obtain ⟨_,_,_,_,_,all⟩ := idc_universal
  obtain ⟨_,_,_,a,i,q,n,r,_⟩ := all _ _ _ _ _ k _ _ _ _ _ v
  obtain ⟨_,l,t,x,y⟩ := idc_again a i
  obtain ⟨u,w⟩ := (sgl_equation.mp k).2
  refine ⟨_,_,_,_,a,k,i,q,l,t,n,r,?_⟩
  intro sign
  cases sign with
  | true => exact fun _ _ _ => (u _ _ _).symm.trans (x _ _ _)
  | false => exact fun _ _ _ => (w _ _ _).symm.trans (y _ _ _)

#print axioms idc_no_pattern
#print axioms idc_no_inner
#print axioms idc_universal
#print axioms idc_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
