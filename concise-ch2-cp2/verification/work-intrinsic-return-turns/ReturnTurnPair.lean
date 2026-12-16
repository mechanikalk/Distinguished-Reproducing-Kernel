import ReturnTurnAcross
import ReturnTurnLinks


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

variable {U V G H : X → X → Prop}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E : Y} {C F : Y → Y → Y → Prop}

/-- Even if neither original incidence is supplied to the correspondence,
    preserving one signed table forces preservation of its partner. -/
theorem tn_one (h : rf_solution Q e K L) (j : rf_solution R E C F)
    (left : ∀ x, ∃ y, T x y) (right : ∀ y, ∃ x, T x y) :
    (ir_carry T K C ↔ ir_carry T L F) ∧
    (ir_carry T K C ↔ Bridge (Links K) (Links C) T ∧ T e E) ∧
    (ir_carry T L F ↔ Bridge (Links L) (Links F) T ∧ T e E) := by
  have pos := fun k : ir_carry T K C => tn_across_compact h j (tn_links left right k)
  have neg := fun l : ir_carry T L F => tn_across_partner h j (tn_links left right l)
  exact ⟨⟨fun k => (pos k).2.mpr ((pos k).1.mp k),
          fun l => (neg l).1.mpr ((neg l).2.mp l)⟩,
    ⟨fun k => ⟨tn_links left right k,(pos k).1.mp k⟩,
      fun z => (tn_across_compact h j z.1).1.mpr z.2⟩,
    ⟨fun l => ⟨tn_links left right l,(neg l).2.mp l⟩,
      fun z => (tn_across_partner h j z.1).2.mpr z.2⟩⟩

/-- The remaining comparison between any two solutions reduces precisely
    to equivalence of their recovered incidences. No frame is prescribed. -/
theorem tn_classification (h : rf_solution Q e K L) (j : rf_solution R E C F) :
    ((∃ D, Bridge (Links K) (Links C) D) ↔
      ∃ D, Bridge (Links K) (Links C) D ∧ D e E ∧
        ir_carry_ops D (Links K) (Links C) e E ∧ ir_carry D K C ∧ ir_carry D L F) ∧
    ((∃ D, Bridge (Links K) (Links C) D) ↔ ∃ D, Bridge (Links L) (Links F) D) := by
  have a := (rf_again h).1
  have b := (rf_again j).1
  have c := (rf_again h).2.1
  have d := (rf_again j).2.1
  refine ⟨⟨?_,fun ⟨D,p,_⟩ => ⟨D,p⟩⟩,?_,?_⟩
  · rintro ⟨_,p⟩
    obtain ⟨_,_,q,r,s,u,v⟩ := tn_align a b p
    exact ⟨_,q,r,s,u,v⟩
  · rintro ⟨_,p⟩
    obtain ⟨_,_,q,_,_,_,v⟩ := tn_align a b p
    exact ⟨_,tn_links q.left q.right v⟩
  rintro ⟨_,p⟩
  obtain ⟨_,_,q,_,_,u,_⟩ := tn_align c d p
  exact ⟨_,tn_links q.left q.right u⟩

/-- Literal entrywise recovery on unchanged names, even with different
    starting relations. -/
theorem tn_partner {P : X → X → Prop} {U V : X → X → X → Prop}
    (h : rf_solution Q e K L) (j : rf_solution P a U V) :
    (Agree K U ↔ Agree L V) ∧ (Agree K U → e=a) := by
  have d := bridge_identity (Links K)
  have r := tn_one h j d.left d.right
  have eq {I J : X → X → X → Prop} : Agree I J ↔ ir_carry Eq I J := by
    constructor
    · intro g x y z u v w xu yv zw
      cases xu
      cases yv
      cases zw
      exact g x y z
    exact fun g _ _ _ => g rfl rfl rfl
  exact ⟨eq.trans (r.1.trans eq.symm),fun k => (r.2.1.mp (eq.mp k)).2⟩

#print axioms tn_one
#print axioms tn_classification
#print axioms tn_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
