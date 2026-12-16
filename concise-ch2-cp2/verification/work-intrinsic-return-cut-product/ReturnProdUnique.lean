import ReturnProdChannels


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

variable {V W A B U₁ W₁ A₁ B₁ : X → Prop}

theorem pm_radii_unique (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (p : pm_channels Q e f o V U W A B) (q : pm_channels Q e f o V U₁ W₁ A₁ B₁) :
    (∀ x, U x ↔ U₁ x) ∧ (∀ x, W x ↔ W₁ x) ∧
    (∀ x, A x ↔ A₁ x) ∧ ∀ x, B x ↔ B₁ x := by
  obtain ⟨v,u,w,a,b,_,i,j,r,c,_⟩ := p
  obtain ⟨_,u',w',a',b',_,i',j',r',c',_⟩ := q
  have cu := (pm_cube_iff h s bd u v).mpr c
  have cu' := (pm_cube_iff h s bd u' v).mpr c'
  have iu : ∀ x, U x ↔ U₁ x := fun x =>
    ⟨mc_root_le h s u u' cu cu' (fun _ t => t) x,mc_root_le h s u' u cu' cu (fun _ t => t) x⟩
  have iw := pm_unique h s bd u w w' r
    (fun x => (pm_congr iu (fun _ => Iff.rfl) x).trans (r' x))
  exact ⟨iu,iw,pm_sum_cancel h s bd (pm_unit_pos s) a a'
    (fun x => (i x).trans ((iu x).trans (i' x).symm)),pm_sum_cancel h s bd w b b'
      (fun x => (j x).trans ((pm_sum_congr iw (fun _ => Iff.rfl) x).trans (j' x)).symm)⟩

theorem pm_radii_real (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (p : pm_channels Q e f o V U W A B) :
    (mc_real Q e f U ↔ mc_real Q e f W) ∧
    (mc_real Q e f U ↔ mc_real Q e f A) ∧ (mc_real Q e f U ↔ mc_real Q e f B) := by
  obtain ⟨_,u,w,a,b,_,i,j,r,_⟩ := p
  have unit : mc_real Q e f (mc_point Q e f e) := ⟨e,adjoint_unit s.1.spine,fun _ => Iff.rfl⟩
  have rw := pm_inv_real h s bd u w r
  refine ⟨rw,pm_shift_real s (pm_unit_pos s) a unit i,rw.trans ⟨?_,?_⟩⟩
  · exact fun real => (pm_shift_real s w b real j).mp unit
  intro real
  exact (pm_shift_real s b w real (fun x => (mc_sum_comm s).trans (j x))).mp unit

/-- A target at or above the unit always has two comparison radii. A
    principal radius is precisely what gives an original diagonal witness. -/
theorem pm_native (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (bd : hr_bounded (Links K) e f) (ed : NormBelow (Links K) e f e d) :
    ∃ U W A B, pm_channels (Links K) e f o (mc_point (Links K) e f d) U W A B ∧
      (mc_real (Links K) e f A ↔ ∃ x, K x x d) ∧
      (mc_real (Links K) e f B ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d) := by
  have od := norm_trans s.1.spine s.from_contact (lub_le s (lub_unit_positive s)) ed
  have v := mc_pos_point s od
  obtain ⟨U,u,c,_⟩ := mc_root h s v
  obtain ⟨W,A,B,p⟩ := pm_from_root h s bd v ed u c
  have m := (mc_principal_root h s od u c).trans (mc_output h s obs d).1.symm
  obtain ⟨_,a,b⟩ := pm_radii_real h s bd p
  exact ⟨U,W,A,B,p,a.symm.trans (m.trans (mc_diagonal h s obs ed).symm),
    b.symm.trans (m.trans (mc_ball h s r obs ed))⟩

#print axioms pm_radii_unique
#print axioms pm_radii_real
#print axioms pm_native
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
