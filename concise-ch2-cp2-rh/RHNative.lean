import RHOrbit
import RHArithmetic
import RHTranslate
import RHReadback
import Response

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop}

/-- The two tables recover the same additive lattice in either orientation.
    The denominator certificates and both off-diagonal equations refer to
    these tables. No spectrum or family of zeros is part of this statement. -/
def NativeLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  NodeLaws Q e o K L ∧ OrientationLaws Q e o K L ∧
  ∃ f, OrbitLaws Q e o f K L ∧
  (∀ M, pmx_map Q M → M o e → rw_step Q e f M →
    ∀ H, RootMotion Q e H → ∀ i, Turn Q e o i → ImageLaws Q e o f i (Walk M H o) ∧
      EuclideanLaws Q e o f i (Walk M H o) ∧ NumberLaws Q e o i M H ∧
      DepthLaws Q e o i (Walk M H o) (Advance M H e o) ∧
      ReadingLaws Q e o f i (Walk M H o) K L) ∧
  ∀ i, Turn Q e o i →
    (∀ x, Phase Q e o K L x ↔ LatticeUnit Q e o i x) ∧
    (∀ x, Generated Q e o K L x ↔ Gaussian Q e o i x) ∧
    LatticeLaws Q e o i ∧ DenominatorLaws Q e o f i K L ∧ FactorLaws Q e o i

theorem native_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z) :
    NativeLaws Q e o K L := by
  obtain ⟨_,arith⟩ := arithmetic_laws w pin k' l'
  refine ⟨node_laws w k' l',orientation_laws w pin k' l',f,orbit_laws w pin k' l',?_,fun i hi =>
    ⟨fun _ => phase_unit w hi k' l',phase_lattice w hi k' l',
      (arith i hi).1,(arith i hi).2,factor_laws w pin hi⟩⟩
  intro N p oe step H h i hi
  obtain ⟨sym,_,_,quiet,bridge,fe,_,grid⟩ := w
  have wn : rw_marked Q e o f N D P := ⟨sym,p,oe,quiet,bridge,fe,step,grid⟩
  exact ⟨walk_images wn pin hi h,walk_euclidean wn pin hi h,number_layers wn pin hi h,
    depth_laws wn pin hi h,reading_laws wn pin hi h k' l'⟩

/-- Each record retains the full original proposition and all of its
    hypotheses. The current tables also carry the regenerated arithmetic. -/
def Readback (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∀ Z U V T, hs_course K L Z U V T →
    (hs_member U V T ↔ Z) ∧ hs_member U V (NativeLaws Q e o U V)

theorem native_history (sol : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ o, Origin Q o ∧ NativeLaws Q e o K L ∧ Readback Q e o K L := by
  obtain ⟨o,f,M,D,P,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,ra_origin w,native_laws w pin k' l',?_⟩
  intro Z U V T path
  obtain ⟨a,b,tz⟩ := hs_course_exact sol pin path
  have read := hs_member_rule (hs_replace_tables sol a b)
  have laws : NativeLaws Q e o U V := native_laws w pin
    (fun x y z => (a x y z).trans (k' x y z)) (fun x y z => (b x y z).trans (l' x y z))
  exact ⟨(read T).symm.trans tz,(read _).mp laws⟩

/-- The forward direction takes only the literal relational datum.
    The record contains the rule used to read arbitrary subsequent records. -/
theorem native_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_member K L
      (hs_shared Q e K L ∧ NativeLaws Q e o K L ∧ Readback Q e o K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,origin,laws,read⟩ := native_history sol pin
  exact ⟨e,o,K,L,origin,(hs_member_rule sol _).mp ⟨hs_at_pair sol pin,laws,read⟩⟩

/-- Read the datum back from the shared geometry in the joint record. -/
theorem native_iff : Concise.ContactInput.datum Q ↔
    ∃ e o K L, Origin Q o ∧ hs_member K L
      (hs_shared Q e K L ∧ NativeLaws Q e o K L ∧ Readback Q e o K L) := by
  refine ⟨native_from_datum,?_⟩
  rintro ⟨e,_,K,L,_,record⟩
  obtain ⟨s,pin⟩ := hs_shared_recover (hs_member_read record).1
  exact hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩

/-- One constructed model works for all propositions and every finite
    course. The record of the readback rule persists as well. -/
theorem native_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧ Origin Q o ∧ NativeLaws Q e o K L ∧
      hs_member K L (Readback Q e o K L) ∧ (∃ A, FullReply K A) ∧
      ∀ Z U V T, hs_course K L Z U V T →
        hs_ongoing Q e U V ∧ (hs_member U V T ↔ Z) ∧
        hs_member U V (NativeLaws Q e o U V) ∧ hs_member U V (Readback Q e o K L) := by
  obtain ⟨X,Q,e,K,L,h,ongoing,_,next,_⟩ := hs_response_exists
  obtain ⟨sol,pin⟩ := hs_shared_recover (hs_ongoing_iff.mp ongoing).1
  obtain ⟨o,origin,laws,read⟩ := native_history sol pin
  refine ⟨X,Q,e,o,K,L,h,origin,laws,(hs_member_rule sol _).mp read,next,?_⟩
  intro Z U V T path
  have restart := (hs_later ongoing path).1
  have here := (hs_shared_recover (hs_ongoing_iff.mp restart).1).1
  exact ⟨restart,(read Z U V T path).1,(read Z U V T path).2,(hs_member_rule here _).mp read⟩

/-- Two tests for prime images using only the frame and contact motions. -/
theorem contact_product (h : Concise.ContactInput.datum Q) :
    ∃ e o f M H, pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧ RootMotion Q e H ∧
      (∀ T, ImmediateImage Q (Walk M H o) T ↔ MotionTest Q (Walk M H o) T) ∧
      ∃ x, MotionTest Q (Walk M H o) (Clears Q e f (Walk M H o) x) := by
  obtain ⟨e,o,_,_,_,record⟩ := native_from_datum h
  obtain ⟨_,⟨i,_,_,_,_,_,turns,_⟩,f,orbit,images,_⟩ := (hs_member_read record).2.1
  have hi := (turns i).mpr (.inl rfl)
  obtain ⟨M,p,oe,step⟩ := orbit.1
  obtain ⟨H,root⟩ := orbit.2.1
  obtain ⟨laws,div,_⟩ := images M p oe step H root i hi
  obtain ⟨x,_,_,_,cover⟩ := laws.2.2.2.2
  have test := div.2.2.2.1
  exact ⟨e,o,f,M,H,p,oe,step,root,test,x,(test _).mp cover⟩

/-- The existence of a point passing the prime test, expressed entirely
    in the language of contacts and forward moves. -/
theorem contact_example (h : Concise.ContactInput.datum Q) :
    ∃ e o f M H x, pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧ RootMotion Q e H ∧
      ImmediateImage Q (Walk M H o) (Clears Q e f (Walk M H o) x) := by
  obtain ⟨e,o,f,M,H,p,oe,step,root,test,x,match'⟩ := contact_product h
  exact ⟨e,o,f,M,H,x,p,oe,step,root,(test _).mpr match'⟩

/-- All three numerical domains arise from the same contact frame. -/
theorem numbers_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f M H i, pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧
      RootMotion Q e H ∧ H e i ∧ Turn Q e o i ∧ NumberLaws Q e o i M H ∧
      EuclideanLaws Q e o f i (Walk M H o) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨H,root⟩ := root_exists w
  obtain ⟨i,hi,ei,_⟩ := root_data w root
  exact ⟨e,o,f,M,H,i,w.2.1,w.2.2.1,w.2.2.2.2.2.2.1,root,ei,hi,
    number_layers w pin hi root,walk_euclidean w pin hi root⟩

/-- No turn or orientation is supplied by the caller. -/
theorem turns_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_member K L (OrientationLaws Q e o K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,origin,laws,_⟩ := native_history sol pin
  exact ⟨e,o,K,L,origin,(hs_member_rule sol _).mp laws.2.1⟩

/-- Both orientations and the common factorization laws are recorded
    together. No turn, external number type or factorization is an input. -/
theorem factors_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_member K L
      (OrientationLaws Q e o K L ∧ ∀ i, Turn Q e o i → FactorLaws Q e o i) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,origin,⟨_,turns,_,_,_,all⟩,_⟩ := native_history sol pin
  exact ⟨e,o,K,L,origin,(hs_member_rule sol _).mp
    ⟨turns,fun i hi => (all i hi).2.2.2.2⟩⟩

/-- The grading and finite set of predecessor images stated purely
    through contacts. The only supplied proposition is the datum. -/
theorem levels_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f M H, pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧ RootMotion Q e H ∧
      LevelLaws Q e o (Walk M H o) (Advance M H e o) := by
  obtain ⟨e,o,_,_,_,record⟩ := native_from_datum h
  obtain ⟨_,⟨i,_,_,_,_,_,turns,_⟩,f,orbit,images,_⟩ := (hs_member_read record).2.1
  obtain ⟨M,p,oe,step⟩ := orbit.1
  obtain ⟨H,root⟩ := orbit.2.1
  have hi := (turns i).mpr (.inl rfl)
  exact ⟨e,o,f,M,H,p,oe,step,root,(images M p oe step H root i hi).2.2.2.1.1⟩

/-- A common marked walk and the two selected tables suffice to read
    the scalar adjoint, inverse and norm on each prime step. -/
theorem readings_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f M H i K L, Origin Q o ∧ pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧
      RootMotion Q e H ∧ Turn Q e o i ∧ hs_member K L
        (hs_shared Q e K L ∧ ReadingLaws Q e o f i (Walk M H o) K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,origin,⟨_,⟨i,_,_,_,_,_,turns,_⟩,f,orbit,images,_⟩,_⟩ := native_history sol pin
  obtain ⟨M,p,oe,step⟩ := orbit.1
  obtain ⟨H,root⟩ := orbit.2.1
  have hi := (turns i).mpr (.inl rfl)
  exact ⟨e,o,f,M,H,i,K,L,origin,p,oe,step,root,hi,
    (hs_member_rule sol _).mp ⟨hs_at_pair sol pin,(images M p oe step H root i hi).2.2.2.2⟩⟩

#print axioms readings_from_datum
#print axioms levels_from_datum
#print axioms factors_from_datum
#print axioms turns_from_datum
#print axioms numbers_from_datum
#print axioms contact_product
#print axioms contact_example
#print axioms native_laws
#print axioms native_history
#print axioms native_from_datum
#print axioms native_iff
#print axioms native_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
