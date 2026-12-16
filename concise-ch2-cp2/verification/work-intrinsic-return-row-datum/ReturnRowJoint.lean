import ReturnRowSolution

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- The contact test may be certified in another frame. No correspondence
    between its witnesses and the chosen calibration is supplied. -/
theorem rw_global (h : Concise.ContactInput.rows Q) (fr : sgl_frame Q e o M) :
    ∀ A B, pmv_pair Q A B → ∀ x y u v, A x u → B y v → ent_same Q x y u v := by
  have base := (ent_marked.mp (sgl_exact.mp fr)).1
  obtain ⟨Y,R,F,d,sep⟩ := rw_construct fr.1 (rw_index_of_frame fr)
  obtain ⟨j,hj⟩ := rw_literal.mp h
  obtain ⟨J,dj⟩ := d.left j
  obtain ⟨K,L,C,T,_,sol,_⟩ := rw_on d dj sep hj
  have ok := sgl_iff.mp (sgl_literal.mp (pure_iff.mpr ⟨_,_,_,sol⟩))
  intro A B p x y u v xu yv
  obtain ⟨_,dx⟩ := d.left x
  obtain ⟨_,dy⟩ := d.left y
  obtain ⟨_,du⟩ := d.left u
  obtain ⟨_,dv⟩ := d.left v
  have same := ent_all ok (rw_pair d p) ⟨_,_,dx,du,xu⟩ ⟨_,_,dy,dv,yv⟩
  exact ent_push_same d.flip dx dy du dv (cpx_pairs base).1 same

theorem rw_with_frame :
    (∃ f D, ls_marked Q e o f M D) ↔ sgl_frame Q e o M ∧ Concise.ContactInput.rows Q := by
  constructor
  · rintro ⟨f,D,w⟩
    exact ⟨(ls_frame.mp ⟨_,_,w⟩).1,rw_literal.mpr ⟨e,o,f,M,D,(rw_fixed.mp w).2⟩⟩
  rintro ⟨fr,h⟩
  exact ls_frame.mpr ⟨fr,fun _ p => rw_global h fr _ _ p e⟩

theorem rw_any (part : ls_partial Q e o f M D) :
    ls_marked Q e o f M D ↔ Concise.ContactInput.rows Q := by
  have fr := ls_partial_frame part
  exact ⟨fun w => (rw_with_frame.mp ⟨_,_,w⟩).2, fun h =>
    ls_joint.mpr ⟨part,(ls_cycle_iff fr).mpr
      (ls_input.mp ⟨e,o,M,rw_with_frame.mpr ⟨fr,h⟩⟩)⟩⟩

theorem rw_joint : Concise.ContactInput.phase Q ↔
    Concise.ContactInput.rows Q ∧ ∃ e o M, sgl_frame Q e o M := by
  apply op_equivalent.trans
  apply ls_literal.trans
  constructor
  · rintro ⟨e,o,M,w⟩
    have b := rw_with_frame.mp w
    exact ⟨b.2,_,_,_,b.1⟩
  rintro ⟨h,e,o,M,fr⟩
  exact ⟨e,o,M,rw_with_frame.mpr ⟨fr,h⟩⟩

theorem rw_across_frame (d : Bridge Q R F) {M' D' : Y → Y → Prop}
    (part : ls_partial R E O I M' D') :
    Concise.ContactInput.rows Q ↔ ls_marked R E O I M' D' :=
  (rw_natural d).trans (rw_any part).symm

theorem rw_recover (fr : sgl_frame Q e o M) :
    Concise.ContactInput.rows Q ↔ ∃ K L, rf_solution Q e K L := by
  constructor
  · exact fun ok => ls_pointed.mp ⟨o,M,rw_with_frame.mpr ⟨fr,ok⟩⟩
  exact fun s => rw_literal.mpr ⟨e,(rw_pointed.mp s).1⟩

#print axioms rw_global
#print axioms rw_with_frame
#print axioms rw_any
#print axioms rw_joint
#print axioms rw_across_frame
#print axioms rw_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
