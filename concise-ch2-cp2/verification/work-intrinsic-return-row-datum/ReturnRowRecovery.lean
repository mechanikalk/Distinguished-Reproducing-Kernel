import ReturnRowDual
import ReturnRowAxis
import ReturnRowJoint
import ReturnRowRead
import ReturnRowRegister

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
/-- Before any coding or name separation, one phase reads every motion. -/
theorem rw_motion (h : Concise.ContactInput.rows Q) :
    ∃ e P, rw_at Q e ∧ (∀ A B, pmv_pair Q A B → sc_pair Q A B) ∧ phl_read Q e P := by
  obtain ⟨e,w⟩ := rw_literal.mp h
  have ref := rw_reflection w
  obtain ⟨o,f,M,D,P,g⟩ := w
  exact ⟨e,P,⟨o,f,M,D,P,g⟩,ref,rw_cyclic g⟩

/-- The original arithmetic and quarter turn at an independently chosen frame. -/
theorem rw_calibrated (fr : sgl_frame Q e o M) (h : Concise.ContactInput.rows Q) :
    ∃ (f : X) (D : X → X → Prop) (K L : X → X → X → Prop), ls_marked Q e o f M D ∧
      (∀ P, op_phase Q e P → op_grid Q e o D P) ∧
      (∀ A C, pmv_pair Q A C → ∀ x y u v, A x u → C y v → ent_same Q x y u v) ∧
      rf_solution Q e K L ∧ rf_solution (mg_other Q) e K L ∧
      (∀ R, rf_solution R e K L ↔ Equivalent R Q ∨ Equivalent R (mg_other Q)) ∧
      (∀ a b, Radial Q e a → Radial Q e b →
        (∃ z, Radial Q e z ∧ ls_add Q e o M a b z ∧ ∀ t, ls_add Q e o M a b t → t=z) ∧
        (∃ z, Radial Q e z ∧ ls_mul Q e o a b z ∧ ∀ t, ls_mul Q e o a b t → t=z) ∧
        ∃ z, Radial Q e z ∧ ls_sub Q e o M a b z ∧ ls_add Q e o M z b a ∧
          ∀ t, ls_sub Q e o M a b t → t=z) ∧
      (∀ a, Radial Q e a → a≠o →
        ∃ b, ls_inverse Q e a b ∧ ls_mul Q e o a b e ∧ ls_mul Q e o b a e ∧
          (∀ z, ls_mul Q e o a z e → z=b) ∧ ∀ z, ls_mul Q e o z a e → z=b) ∧
      ∃ H i n j, pmv_pair Q H H ∧ H e i ∧ H i n ∧ H n j ∧ H j e ∧ e≠n ∧ i≠j ∧
        ls_star Q e o e e ∧ ls_star Q e o i j ∧ mg_opposite Q i j ∧ ls_inverse Q e i j ∧
        (∀ {x y z}, H x y → H y z → mg_opposite Q x z) ∧
        ∀ x y u v, H x u → H y v → ent_same Q x y u v := by
  obtain ⟨f,D,w⟩ := rw_with_frame.mpr ⟨fr,h⟩
  obtain ⟨K,L,sol⟩ := ls_pointed.mp ⟨o,M,f,D,w⟩
  refine ⟨f,D,K,L,w,fun _ => op_build w,rw_global h fr,sol,(mg_dual sol).1,fun _ => mg_exact sol,?_,?_,?_⟩
  · intro a b ra rb
    obtain ⟨z,rz,sub,back,only,_⟩ := ls_difference w ra rb
    exact ⟨ls_sum w ra rb,ls_product w ra rb,z,rz,sub,back,only⟩
  · intro a ra ne
    obtain ⟨_,_,b,_,_,_,_,_,_,_,_,_,inv,_,ab,ba,_,_,u,v,_⟩ := ls_reversals w ra ne
    exact ⟨b,inv,ab,ba,u,v⟩
  obtain ⟨H,i,n,j,both,ei,hn,nj,je,ne,ij,_,_,se,star,opp,inv,_,_,twice,all,_⟩ := ls_quarter w
  exact ⟨H,i,n,j,both,ei,hn,nj,je,ne,ij,se,star,opp,inv,fun xy yz => twice xy yz,all⟩



/-- Both faces are supported by the very same tables, even on a presentation
    with repeated names. The complete statement can repeatedly be registered. -/
theorem rw_recovery :
    Concise.ContactInput.rows Q ∧ rw_indexed Q ↔
    ∃ e K L, rw_solution Q e K L ∧ rw_solution (mg_other Q) e K L ∧
      ¬ Equivalent Q (mg_other Q) ∧ Equivalent (mg_other (mg_other Q)) Q ∧
      (∀ D, Bridge (mg_other Q) (mg_other Q) D ↔ Bridge Q Q D) ∧
      (∀ D, rw_solution D e K L ↔ Equivalent D Q ∨ Equivalent D (mg_other Q)) ∧
      ((Equivalent Q (Links K) ∧ Equivalent (mg_other Q) (Links L)) ∨
       (Equivalent Q (Links L) ∧ Equivalent (mg_other Q) (Links K))) ∧
      ∀ T, pure_chain K L
        ((Concise.ContactInput.rows Q ∧ rw_indexed Q) ∧
         (Concise.ContactInput.rows (mg_other Q) ∧ rw_indexed (mg_other Q)) ∧
         (Concise.ContactInput.phase Q ↔
          Concise.ContactInput.rows Q ∧ ∃ a z N, sgl_frame Q a z N) ∧
         ((∃ U V, rw_solution Q e U V) ↔ rw_at Q e ∧ rw_axis_codes Q e) ∧
         (∀ D, rw_solution D e K L ↔ Equivalent D Q ∨ Equivalent D (mg_other Q)) ∧
         ∀ P R, pure_chain K L P R → (R ↔ P)) T → T := by
  constructor
  · intro h
    obtain ⟨e,K,L,s⟩ := rw_answer_iff.mpr h
    have d := rw_dual s
    have r := rw_twice_other s
    exact ⟨e,K,L,s,d.1,r.1,r.2,fun _ => rw_symmetries s,fun _ => rw_fibre s,d.2,
      rw_register _ ⟨h,rw_answer_iff.mp ⟨e,K,L,d.1⟩,rw_joint,rw_local_answer,
        fun _ => rw_fibre s,fun _ _ c => rw_chain_iff s c⟩ X Q e K L s⟩
  exact fun ⟨e,K,L,s,_⟩ => rw_answer_iff.mp ⟨e,K,L,s⟩

#print axioms rw_motion
#print axioms rw_calibrated
#print axioms rw_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
