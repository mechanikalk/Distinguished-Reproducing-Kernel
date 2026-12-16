import ReturnOneLiteral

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
/-- Recover both faces, every eligible phase and the scalar laws at
    the same witnesses. Recover all shifted contacts as well. -/
theorem op_recovery (h : Concise.ContactInput.phase Q) :
    ∃ (e o f : X) (B D : X → X → Prop) (K L : X → X → X → Prop),
      let M := pt_shift Q B
      op_observed Q e o f B D ∧ Equivalent B (Chain M Q) ∧ ls_marked Q e o f M D ∧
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
  obtain ⟨e,o,B,f,D,r⟩ := op_literal.mp h
  obtain ⟨w,read⟩ := pt_readback (op_observe.mp r)
  let M := pt_shift Q B
  obtain ⟨K,L,sol⟩ := ls_pointed.mp ⟨o,M,f,D,w⟩
  refine ⟨e,o,f,B,D,K,L,r,read,w,fun _ => op_build w,(ls_universal w).2,sol,(mg_dual sol).1,fun _ => mg_exact sol,?_,?_,?_⟩
  · intro a b ra rb
    obtain ⟨z,rz,sub,back,only,_⟩ := ls_difference w ra rb
    exact ⟨ls_sum w ra rb,ls_product w ra rb,z,rz,sub,back,only⟩
  · intro a ra ne
    obtain ⟨_,_,b,_,_,_,_,_,_,_,_,_,inv,_,ab,ba,_,_,u,v,_⟩ := ls_reversals w ra ne
    exact ⟨b,inv,ab,ba,u,v⟩
  obtain ⟨H,i,n,j,both,ei,hn,nj,je,ne,ij,_,_,se,star,opp,inv,_,_,twice,all,_⟩ := ls_quarter w
  exact ⟨H,i,n,j,both,ei,hn,nj,je,ne,ij,se,star,opp,inv,fun xy yz => twice xy yz,all⟩


/-- Even the equivalence with each earlier statement and the rule for
    testing any phase can be re-read inside the two solution tables. -/
theorem op_fold (h : Concise.ContactInput.phase Q) :
    ∃ e K L, rf_solution Q e K L ∧
      ∀ Z, pure_chain K L
        (Concise.ContactInput.phase Q ∧
          (Concise.ContactInput.phase Q ↔ Concise.ContactInput.datum Q) ∧
          (Concise.ContactInput.phase Q ↔ ∃ m U V, rf_solution Q m U V) ∧
          (∀ m z f M D, ls_partial Q m z f M D →
            (∃ P, op_phase Q m P) ∧
            ∀ P, op_phase Q m P → (ls_marked Q m z f M D ↔ op_cycle Q m z P)) ∧
          ∀ P R, pure_chain K L P R → (R ↔ P)) Z → Z := by
  obtain ⟨e,K,L,sol⟩ := op_solution.mp h
  exact ⟨e,K,L,sol,pure_register _ ⟨h,op_prior,op_solution,
    fun _ _ _ _ _ => op_independent,fun _ _ c => pure_chain_iff sol c⟩ X Q e K L sol⟩

#print axioms op_recovery
#print axioms op_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
