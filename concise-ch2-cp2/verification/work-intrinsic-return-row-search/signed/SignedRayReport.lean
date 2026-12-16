import SignedRayEvery
import SignedRayTriangle
import SignedOrbitReport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open Concise.ContactInput (edgeReturn)

/-- The four-point frame has live comparisons and satisfies the
    two-placement test. No change of mark can give it a solution. -/
theorem hs_ray_failure :
    ∃ (Q : (Bool × Bool) → (Bool × Bool) → Prop), ∃ e o N,
      hs_ray_frame Q e o e Eq N ∧ (∃ x, Q x e) ∧ ¬ ∃ i K L, rax_solution Q i K L := by
  obtain ⟨Q,e,o,N,frame,hit,empty⟩ := hs_ray_triangle
  refine ⟨Q,e,o,N,frame,hit,?_⟩
  rintro ⟨i,K,L,s⟩
  exact (hs_ray_back s).1 empty

/-- There is no reference to an incident level in the input. -/
theorem hs_ray_input :
    ((∃ e o f R N, hs_ray_frame Q e o f R N) ∧
      (¬ ∀ x y, Aligned Q x y → ¬ Q x y)) ↔ ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨⟨e,o,f,R,N,frame⟩,some⟩
    exact (hs_ray_iff frame).mpr ((hs_ray_transverse frame).mp some)
  rintro ⟨i,K,L,s⟩
  obtain ⟨some,base⟩ := hs_ray_back s
  exact ⟨⟨i,base⟩,some⟩

/-- Alternatively require two distinct directions. The proof
    produces an incident pair on a line from that distinction. -/
theorem hs_ray_edge :
    edgeReturn Q ↔ ∃ e o f R N, hs_ray_frame Q e o f R N ∧ ¬ Aligned Q e f := by
  constructor
  · intro h
    obtain ⟨i,marked⟩ := rw_literal.mp (ce_rows.mp h)
    obtain ⟨K,L,s⟩ := un_support.mp marked
    obtain ⟨some,o,f,R,N,frame⟩ := hs_ray_back s
    exact ⟨i,o,f,R,N,frame,(hs_ray_transverse frame).mp some⟩
  rintro ⟨e,o,f,R,N,frame,off⟩
  obtain ⟨i,K,L,s⟩ := (hs_ray_iff frame).mpr off
  exact ce_rows.mpr (rw_literal.mpr ⟨i,un_support.mpr ⟨K,L,s⟩⟩)

/-- Recover the actual statement used for admission and the
    geometry at the selected unit in one record on both tables. -/
theorem hs_ray_record :
    ((∃ e o f R N, hs_ray_frame Q e o f R N) ∧
      (¬ ∀ x y, Aligned Q x y → ¬ Q x y)) ↔
    ∃ i z d K L, pure_record K (pure_record L
      (hs_geometry Q i z d K L ∧
        (∃ e o f R N, hs_ray_frame Q e o f R N) ∧
        (¬ ∀ x y, Aligned Q x y → ¬ Q x y))) := by
  constructor
  · intro input
    obtain ⟨i,K,L,s⟩ := hs_ray_input.mp input
    obtain ⟨z,d,g⟩ := hs_report s
    exact ⟨i,z,d,K,L,(au_both (rax_solution_iff.mp s)).mpr ⟨g,input⟩⟩
  rintro ⟨i,_,_,K,L,record⟩
  have s := (pure_record_read (pure_record_read record)).1.2.1
  exact hs_ray_input.mpr ⟨i,K,L,s⟩

/-- The record can also retain the original witnesses on an
    arbitrary starting direction. Include the opposite solution and
    its exact comparison to the first solution. -/
theorem hs_ray_fold (frame : hs_ray_frame Q e o f R N) (off : ¬ Aligned Q e f) :
    ∃ i j z d a K L K' L', ∀ T, pure_chain K L
      (hs_geometry Q i z d K L ∧ hs_ray_frame Q e o f R N ∧ ¬ Aligned Q e f ∧
       (∀ x, ¬ Origin Q x ↔ ∃ u v A B, hs_ray_frame Q x u v A B ∧ ¬ Aligned Q x v) ∧
       rax_solution Q j K' L' ∧ IntrinsicSum Q i j a ∧ ¬ SameRow Q i j ∧
       ap_value Q i a i i i ∧ ap_value Q i a j j i ∧
       ∀ b c, IntrinsicSum Q b c a → ∀ x y,
         (K x y b ↔ K' x y c) ∧ (L x y b ↔ L' x y c)) T → T := by
  obtain ⟨i,j,a,K,L,K',L',s,t,ij,sep,ii,jj,_,outputs⟩ :=
    hs_ray_both frame ((hs_ray_transverse frame).mpr off)
  obtain ⟨z,d,g⟩ := hs_report s
  refine ⟨i,j,z,d,a,K,L,K',L',rax_register _ ?_ X Q i K L s⟩
  refine ⟨g,frame,off,?_,t,ij,sep,ii,jj,outputs⟩
  exact fun _ => ⟨fun h => hs_ray_every.mpr ⟨⟨i,K,L,s⟩,h⟩,fun h => (hs_ray_every.mp h).2⟩

#print axioms hs_ray_failure
#print axioms hs_ray_input
#print axioms hs_ray_edge
#print axioms hs_ray_record
#print axioms hs_ray_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
