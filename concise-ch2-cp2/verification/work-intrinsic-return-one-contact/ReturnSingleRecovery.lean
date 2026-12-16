import ReturnSingleCell
import ReturnSingleTower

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
theorem sgl_arithmetic (ok : Concise.ContactInput.datum Q) :
    ∃ e o M D N, sgl_frame Q e o M ∧
      ((D=Eq ∧ N=M) ∨ (Q e e ∧ D=po_neg Q o ∧ N=Chain (po_neg Q o) M)) ∧
      (∀ x y, ∃ t, ent_kernel Q e x y t ∧ ∀ z, ent_kernel Q e x y z → z=t) ∧
      (∃ k, Radial Q e k ∧ ∀ x y, Q x y ↔ ent_kernel Q e x y k) ∧
      (∀ x y t, ent_kernel Q e x y t ↔ Projective.pairing (ProbeHit Q D) e y x t) ∧
      ∃ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop) (E I O : Y),
        Bridge (ProbeHit Q D) R F ∧ F e E ∧ F o O ∧ Spine R E I O ∧ Anchor R E ∧
        ∀ a b z a' b' z', Radial Q e a → Radial Q e b → Radial Q e z →
          F a a' → F b b' → F z z' →
          (ent_mul (ent_kernel Q e) e a b z ↔ Times R E I a' b' z') ∧
          (ent_add (ent_kernel Q e) e o N a b z ↔ Plus R E I a' b' z') := by
  obtain ⟨e,o,M,D,N,h,rest⟩ := ent_arithmetic (sgl_iff.mp (sgl_literal.mp ok))
  exact ⟨e,o,M,D,N,sgl_forward h,rest⟩

theorem sgl_test (fr : sgl_frame Q e o M) (ne : ¬ ent_same Q x y y x) :
    sgl_match Q x y ↔ sgl_compare Q x y := by
  constructor
  · intro test A B p u v w z xu yv wx zy
    have old := sgl_exact.mp fr
    have ok := sgl_iff.mp (sgl_literal.mp ((sgl_one fr ne).mpr test))
    obtain ⟨H,J,q,hit⟩ := sgl_signal fr ne p xu yv
    exact ⟨H,J,q,hit,((zcn_cell old ne).mp ok A B p u v w z xu yv wx zy H J q).mp hit⟩
  intro test A B p
  obtain ⟨u,xu⟩ := p.1.1 x
  obtain ⟨v,yv⟩ := p.1.1 y
  obtain ⟨w,wx⟩ := p.2.1.2.1 x
  obtain ⟨z,zy⟩ := p.2.1.2.1 y
  obtain ⟨H,J,q,hit⟩ := test A B p u v w z xu yv wx zy
  exact ⟨u,v,w,z,H,J,xu,yv,wx,zy,q,hit⟩

theorem sgl_one_iff : Concise.ContactInput.datum Q ↔
    ∃ e o M, sgl_frame Q e o M ∧ ∃ t, ¬ ent_same Q e t t e ∧ sgl_match Q e t := by
  constructor
  · intro ok
    obtain ⟨e,o,M,h,_⟩ := sgl_literal.mp ok
    obtain ⟨t,ne,iff⟩ := sgl_choose h
    exact ⟨e,o,M,h,t,ne,iff.mp ok⟩
  rintro ⟨e,o,M,h,t,ne,k⟩
  exact (sgl_one h ne).mpr k

/-- The frame and one successful cell are sufficient for the
original solution at the same mark, with the same two tables. -/
theorem sgl_fixed (fr : sgl_frame Q e o M) (ne : ¬ ent_same Q x y y x) :
    sgl_match Q x y ↔ rf_solution Q e (Dual Q e true) (Dual Q e false) :=
  (sgl_one fr ne).symm.trans (sgl_literal.trans
    ⟨fun ok => sgl_equation.mpr ⟨⟨ok,o,M,fr⟩,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩,
      fun s => (sgl_equation.mp s).1.1⟩)

#print axioms sgl_arithmetic
#print axioms sgl_test
#print axioms sgl_one_iff
#print axioms sgl_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
