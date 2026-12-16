import ReturnProdRadius
import ReturnProdShift
import ReturnProdPrincipal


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

theorem pm_sum_above (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V) :
    ∀ x, U x → mc_sum Q e f U V x := by
  intro x ux
  have p := s.1.spine
  exact mc_sum_intro s u.1 v.1 ux v.2
    ((Seed.moves p.incidence p.moves).plus_zero (mc_fixed u.1 ux).1 p.origin)

theorem pm_make (h : rf_law Q e o) (s : Start Q e f o)
    (v : mc_pos Q e f o V) (u : mc_pos Q e f o U) (w : mc_pos Q e f o W)
    (a : mc_pos Q e f o A) (b : mc_pos Q e f o B)
    (i : ∀ x, mc_sum Q e f (mc_point Q e f e) A x ↔ U x)
    (j : ∀ x, mc_sum Q e f W B x ↔ mc_point Q e f e x)
    (r : ∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x)
    (c : ∀ x, pm_third Q e f o U x ↔ V x) : pm_channels Q e f o V U W A B := by
  have p := s.1.spine
  have live := pm_witness s w u ((pm_comm s).mpr ((r e).mpr (norm_refl p (adjoint_unit p).1)))
  refine ⟨v,u,w,a,b,live,i,j,r,c,fun x => (pm_comm s).trans ?_⟩
  exact (pm_congr (fun y => (c y).symm) (fun _ => Iff.rfl) x).trans (pm_third_inv h s u w r x)

theorem pm_from_root (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (v : mc_pos Q e f o V) (ve : V e) (u : mc_pos Q e f o U)
    (c : mc_cubes Q e f o U V) : ∃ W A B, pm_channels Q e f o V U W A B := by
  have cube := (pm_cube_iff h s bd u v).mp c
  have ue := (pm_unit_cube h s u).mpr ((cube e).mpr ve)
  obtain ⟨W,w,_,r⟩ := pm_inverse h s bd u ⟨e,ue,lub_unit_positive s⟩
  obtain ⟨A,a,i⟩ := pm_shift h s bd u (pm_unit_pos s) (fun _ => mc_down s u.1 ue)
  obtain ⟨B,b,j⟩ := pm_shift h s bd (pm_unit_pos s) w ((pm_cross_unit h s u w r).mp ue)
  exact ⟨W,A,B,pm_make h s v u w a b i j r cube⟩

theorem pm_range (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∃ U W A B, pm_channels Q e f o V U W A B) ↔ mc_pos Q e f o V ∧ V e := by
  constructor
  · rintro ⟨U,W,A,B,v,u,_,a,_,_,i,_,_,cube,_⟩
    have p := s.1.spine
    have ue := (i e).mp (pm_sum_above s (pm_unit_pos s) a e (norm_refl p (adjoint_unit p).1))
    exact ⟨v,(cube e).mp ((pm_unit_cube h s u).mp ue)⟩
  rintro ⟨v,ve⟩
  obtain ⟨U,u,c,_⟩ := mc_root h s v
  exact ⟨U,pm_from_root h s bd v ve u c⟩

theorem pm_compact (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∃ V U W B, pm_channels Q e f o V U W A B) ↔ mc_pos Q e f o A := by
  refine ⟨fun ⟨_,_,_,_,_,_,_,a,_⟩ => a,?_⟩
  intro a
  have p := s.1.spine
  have u := pm_sum_pos s (pm_unit_pos s) a
  have ue := pm_sum_above s (pm_unit_pos s) a e (norm_refl p (adjoint_unit p).1)
  obtain ⟨W,w,_,r⟩ := pm_inverse h s bd u ⟨e,ue,lub_unit_positive s⟩
  obtain ⟨B,b,j⟩ := pm_shift h s bd (pm_unit_pos s) w ((pm_cross_unit h s u w r).mp ue)
  exact ⟨_,_,W,B,pm_make h s (pm_third_pos s u) u w a b (fun _ => Iff.rfl) j r (fun _ => Iff.rfl)⟩

theorem pm_interior (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∃ V U W A, pm_channels Q e f o V U W A B) ↔
      mc_pos Q e f o B ∧ ∃ W, mc_pos Q e f o W ∧ pm_live Q e o W ∧
        ∀ x, mc_sum Q e f W B x ↔ mc_point Q e f e x := by
  refine ⟨fun ⟨_,_,_,_,_,_,w,_,b,l,_,j,_⟩ => ⟨b,_,w,l,j⟩,?_⟩
  rintro ⟨b,W,w,live,j⟩
  obtain ⟨U,u,_,rev⟩ := pm_inverse h s bd w live
  have r : ∀ x, pm_mul Q e f o U W x ↔ mc_point Q e f e x := fun x => (pm_comm s).trans (rev x)
  have ue := (pm_cross_unit h s u w r).mpr (fun x wx => (j x).mp (pm_sum_above s w b x wx))
  obtain ⟨A,a,i⟩ := pm_shift h s bd u (pm_unit_pos s) (fun _ => mc_down s u.1 ue)
  exact ⟨_,U,W,A,pm_make h s (pm_third_pos s u) u w a b i j r (fun _ => Iff.rfl)⟩

#print axioms pm_sum_above
#print axioms pm_make
#print axioms pm_from_root
#print axioms pm_range
#print axioms pm_compact
#print axioms pm_interior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
