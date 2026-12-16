import TrackRead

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

variable {p q r s n g : X}

open Concise.ContactInput

/-- All clauses refer to one marked solution. None of the limit or
    cofinality conditions is a premise of the reconstruction. -/
def trq_report (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop) :=
  (∀ x, trq_orbit Q e o d x → ro_less Q e o x d ∧
    ∃ y, trq_move Q e o d x y ∧ trq_orbit Q e o d y ∧ ro_less Q e o x y) ∧
  (∀ x y z a b, ro_positive Q e o x → ro_positive Q e o y → IntrinsicSum Q x x z →
    trm_cell Q e o K L y a b →
      (trq_move Q e o d x y ↔ am_mul Q e o y a z) ∧
      (trq_move Q e o d x y ↔ am_mul Q e o z b y)) ∧
  (∀ x y u v a i, trq_move Q e o d x u → trq_move Q e o d y v →
    trm_ratio Q e o K L x y a → trm_ratio Q e o K L u v i →
    trq_move Q e o e a i ∧ (SameRow Q a i ↔ SameRow Q x y)) ∧
  (trq_fine Q e o d ↔ tr_marks Q e o) ∧
  (trq_close Q e o d K L ↔ tr_marks Q e o) ∧
  (trq_thin Q e o d ↔ tr_free Q e o) ∧
  (∀ s, cq_lub Q e o (trq_orbit Q e o d) s ↔
    tr_free Q e o ∧ ro_positive Q e o s ∧ cq_cube Q e o s d) ∧
  (∀ s, trq_approach Q e o d s ↔ tr_marks Q e o ∧ ro_positive Q e o s ∧ cq_cube Q e o s d) ∧
  ((∃ s, cq_lub Q e o (trq_orbit Q e o d) s) ↔ tr_free Q e o ∧ ∃ x, K x e d) ∧
  ((∃ s, trq_approach Q e o d s) ↔ tr_marks Q e o ∧ ∃ x, L x e d) ∧
  ((∃ x, K x e d) ↔ ∃ x, L x e d)

theorem trq_build (w : rw_marked Q e o f M D P)
    (read : Concise.ContactInput.readings Q e K L) (ee : IntrinsicSum Q e e d) :
    trq_report Q e o d K L := by
  have pd := trq_two w ee
  refine ⟨?_,fun _ _ _ _ _ => trq_balance w read ee,
    fun _ _ _ _ _ _ xu yv xy uv =>
      ⟨trm_ratio_move w read pd xu yv xy uv,trq_ratio_fixed w read pd xu yv xy uv⟩,
    trq_fine_iff w ee,trq_close_marks w read ee,trq_thin_iff w ee,
    fun _ => trq_sup_iff w ee,fun _ => trq_approach_iff w ee,trq_columns w read ee⟩
  intro x hx
  obtain ⟨px,_,grow⟩ := trq_grow w ee hx
  obtain ⟨y,xy⟩ := trm_next w pd px
  exact ⟨trq_inside w ee hx,y,xy,trq_push hx xy,grow _ xy⟩

theorem trq_return (h : edgeReturn Q) :
    let R := tl_missing (translateAll Q)
    ∃ e o d K L, rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      Concise.ContactInput.readings R e K L ∧ IntrinsicSum Q e e d ∧
      ∀ T, pure_chain K L
        (edgeReturn Q ∧ (edgeReturn Q ↔ rows Q) ∧ Equivalent Q R ∧ edgeReturn R ∧
          trq_report Q e o d K L ∧ trq_report R e o d K L ∧
          cq_findings Q e o K L ∧ (∀ Z W, pure_chain K L Z W → (W ↔ Z))) T → T := by
  obtain ⟨e,o,f,M,D,P,w,_⟩ := ixc_select (ce_previous.mp h)
  obtain ⟨d,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨a,again,_⟩ := tl_repeat (ce_rows.mp h)
  have r := tl_pair w
  have b := tl_again w a r
  have s := au_build w
  exact ⟨e,o,d,_,_,rax_solution_iff.mpr s,r,b,ee,
    au_register _ ⟨h,ce_rows,a,ce_rows.mpr again,trq_build w r ee,
      trq_build (au_marked a w) b ((a.sum _ _ _).mp ee),cq_readings w r,
      fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

#print axioms trq_report
#print axioms trq_build
#print axioms trq_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
