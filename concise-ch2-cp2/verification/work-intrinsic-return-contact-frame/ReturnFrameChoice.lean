import ReturnFrameDatum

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

/-- The input distinguishes the two dynamics constructively. In the
first case the displacement translates. In the second it interchanges
the marks and reverses the input to translation. -/
theorem cf_dynamics (h : cf_frame Q e o M) :
    ((∀ x, ¬ Q x x) ∧ uc_base Q e o M ∧
      ∀ x y z, M x y → IntrinsicSum Q e x z → SameRow Q y z) ∨
    (Q e e ∧ M e o ∧ (∀ x y z, M x y → M y z → SameRow Q x z) ∧
      uc_base (po_flip Q o) e o (Chain (po_neg Q o) M) ∧
      ∀ x y z, Chain (po_neg Q o) M x y → IntrinsicSum Q e x z → SameRow Q y z) := by
  rcases cf_cases h with b|⟨loop,b⟩
  · exact .inl ⟨mt_clean b.1 b.2.1 b.2.2.1 b.2.2.2,b,fun _ _ _ => cf_translation b⟩
  have g := (cf_unmarked h).2.2.2
  obtain ⟨eo,r⟩ := cf_reflect g loop
  exact .inr ⟨loop,eo,r,b,fun _ _ _ => cf_loop_step g loop⟩

/-- A square formed at the origin by one step and the transverse
conjugate tests precisely which orientation is growing. -/
theorem cf_orientation (h : cf_frame Q e o M)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e) :
    ((∀ x, ¬ Q x x) ↔ ∃ u v, M f u ∧ ir_push (Reverse D) M e v ∧ SameRow Q u v) ∧
    (Q e e ↔ M e o) := by
  obtain ⟨ne,zero,turns,_⟩ := cf_unmarked h
  have step := h.2.1
  have go := cf_square h.1 step turns ne q d fe
  constructor
  · apply Iff.trans _ go
    exact ⟨fun clean => (cf_cases h).elim (fun b => b.2.2.1)
      (fun b => (clean _ b.1).elim),fun free => mt_clean h.1 step free turns⟩
  exact ⟨fun loop => (cf_reflect (cf_unmarked h).2.2.2 loop).1,
    fun eo => (step.2.2 _ _ eo).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)⟩

/-- The column and displacement used in full recovery are constructed
on the original labels. In either orientation they give the same
translation on rows of Q. -/
theorem cf_normalize (h : cf_frame Q e o M)
    (test : ∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) :
    ∃ D N, sc_pair Q D D ∧ uc_process (ProbeHit Q D) e o N ∧
      (((∀ x, ¬ Q x x) ∧ D=Eq ∧ N=M) ∨
       (Q e e ∧ D=po_neg Q o ∧ N=Chain (po_neg Q o) M)) ∧
      ∀ x y z, N x y → IntrinsicSum Q e x z → SameRow Q y z := by
  rcases cf_dynamics h with ⟨clean,b,add⟩|⟨loop,_,_,b,add⟩
  · have v : uc_base (ProbeHit Q Eq) e o M :=
      cf_move_base (fun x y => (identity_probe x y).symm) b
    exact ⟨Eq,M,sc_refl Q,(uc_before h.1 (sc_refl Q) v).mp test,.inl ⟨clean,rfl,rfl⟩,add⟩
  have d := (cf_opposite (cf_unmarked h).2.2.2).1
  exact ⟨_,_,d,(uc_before h.1 d b).mp test,.inr ⟨loop,rfl,rfl⟩,add⟩

/-- At the very same e the incidence and trials determine both tables. -/
theorem cf_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      ((∀ H J, sc_pair Q H H → sc_pair Q J J → co_overlap Q H J) ∧
        ∃ o M, cf_frame Q e o M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply uc_equation.trans
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨w,D,M,sym,test,l,r,k,b⟩
    exact ⟨test,w,cf_recover sym (uc_local sym l r k b) b⟩
  rintro ⟨test,w,M,h⟩
  obtain ⟨D,N,d,g,_⟩ := cf_normalize h test
  exact ⟨w,D,N,h.1,(uc_marked h.1).mpr ⟨d,uc_equivalent.mp g⟩⟩

theorem cf_solution : cf_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  cf_exact.trans uc_solution

#print axioms cf_dynamics
#print axioms cf_orientation
#print axioms cf_normalize
#print axioms cf_equation
#print axioms cf_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
