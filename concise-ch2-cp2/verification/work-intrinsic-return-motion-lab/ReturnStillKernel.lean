import ReturnStillRows
import ReturnEntryDatum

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

/-- In the stationary case the two possible output labels are
exactly the reference and its partner. -/
theorem still_kernel (h : pmx_base Q e o M) (fixed : rb_still Q e) :
    ent_kernel Q e x y t ↔ ((t=e ∧ Q x y) ∨ (t=o ∧ ¬ Q x y)) := by
  obtain ⟨_,_,ee,_,axis,_⟩ := pmr_still h fixed
  have miss := (pmr_exception h).2.1
  have no : ¬ Q e o := fun eo => miss ⟨e,ee,h.1 _ _ eo⟩
  constructor
  · rintro ⟨rt,c⟩
    have bit := (still_bits h fixed).mp c
    rcases axis _ rt with rfl|rfl
    · exact .inl ⟨rfl,bit.mpr ee⟩
    exact .inr ⟨rfl,fun xy => no (bit.mp xy)⟩
  rintro (⟨rfl,xy⟩|⟨rfl,xy⟩)
  · exact ⟨.inl rfl,(still_bits h fixed).mpr ⟨fun _ => ee,fun _ => xy⟩⟩
  exact ⟨.inr miss,(still_bits h fixed).mpr ⟨fun z => (xy z).elim,fun z => (no z).elim⟩⟩

/-- Strictly more than the bit can replace the reference-row
direction test, while retaining the same shift calibration. -/
theorem still_frame :
    ent_frame Q e o M ↔ ent_base Q e o M ∧
      (∃ G, pmv_pair Q G G ∧ Chain G Q e e) ∧
      ¬ ∀ x y u v, (Q x y ↔ Q u v) → ent_same Q x y u v := by
  apply ent_marked.trans
  constructor
  · rintro ⟨b,r⟩
    exact ⟨ent_base_iff.mpr (pmx_restore b),(ent_diagonal b).mp r,
      (still_refinement.mpr ⟨b,r⟩).2.2⟩
  rintro ⟨h,d,bad⟩
  have base := ent_base_iff.mp h
  have active : ¬ rb_still Q e := fun s =>
    bad fun _ _ _ _ => (still_bits base s).mpr
  have b := (pmr_read base active).1
  exact ⟨b,(ent_diagonal b).mpr d⟩

/-- A third output label anywhere gives the same criterion. -/
theorem still_third :
    ent_frame Q e o M ↔ ent_base Q e o M ∧
      (∃ G, pmv_pair Q G G ∧ Chain G Q e e) ∧
      ∃ x y t, ent_kernel Q e x y t ∧ t≠e ∧ t≠o := by
  apply ent_marked.trans
  constructor
  · rintro ⟨b,r⟩
    obtain ⟨a,ne,miss⟩ := pmr_miss b r
    obtain ⟨_,k,ek⟩ := cpx_pairs b
    exact ⟨ent_base_iff.mpr (pmx_restore b),(ent_diagonal b).mp r,e,a,a,
      ⟨.inr miss,ent_equiv.1 e a⟩,fun eq => miss ⟨k,ek,eq.symm ▸ ek⟩,ne⟩
  rintro ⟨h,d,x,y,t,k,ne,no⟩
  have base := ent_base_iff.mp h
  have active : ¬ rb_still Q e := by
    intro s
    rcases (still_kernel base s).mp k with z|z
    · exact ne z.1
    exact no z.1
  have b := (pmr_read base active).1
  exact ⟨b,(ent_diagonal b).mpr d⟩

#print axioms still_kernel
#print axioms still_frame
#print axioms still_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
