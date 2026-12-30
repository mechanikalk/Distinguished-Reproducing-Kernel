import RHDefectProjector
import RHFactorReturn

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- The two and five tests on the same recovered tables. The conclusions
    apply to every normalized representative. The final implication
    excludes the orthogonal case when the affine distance is short. -/
def DefectProjectorLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  ProjectorLaws Q e o f i K L ∧ MarkerFactorLaws Q e o f i K L ∧
  ∃ n d m, IntrinsicSum Q e e n ∧ IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧
    ∀ a b c, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → Aligned Q e c →
      ∃ z t, CoefficientShift Q e o n a b z ∧ CoefficientShift Q e o m a c t ∧
        (∀ u, CoefficientShift Q e o n a b u → u = z) ∧
        (∀ v, CoefficientShift Q e o m a c v → v = t) ∧
        (∃ x y, DefectPairPoint Q e o f a b c x y) ∧
        ∀ x y, DefectPairPoint Q e o f a b c x y →
          (CarrierTrace Q e o f (Chain (Projector Q e o true (e,x)) (Projector Q e o true (e,y))) e ↔
             am_star Q e o z z ∧ am_star Q e o t t) ∧
          (ProjectorsCommute Q e o true (e,x) (e,y) ↔ BracketSpread Q e o f true (e,x) (e,y) o) ∧
          (ProjectorsCommute Q e o true (e,x) (e,y) ↔ hs_pair Q e o true e x e y o ∨
             (am_star Q e o z z ∧ am_star Q e o t t)) ∧
          ∀ u r g, IntrinsicSum Q y u x → ap_value Q e o u u r →
            IntrinsicSum Q r g d → ro_positive Q e o g →
            (ProjectorsCommute Q e o true (e,x) (e,y) ↔ am_star Q e o z z ∧ am_star Q e o t t)

theorem defect_projector_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : DefectProjectorLaws Q e o f i K L := by
  obtain ⟨_,n,d,m,ee,nn,five,all⟩ := label_laws w pin k' l' hi
  refine ⟨projector_laws w pin k' l' hi,marker_factor_laws w pin k' l' hi,n,d,m,ee,nn,five,?_⟩
  intro a b c ra na rb rc
  obtain ⟨z,t,zs,ts,uz,ut,_,crit⟩ := all a b c ra na rb rc
  refine ⟨z,t,zs,ts,uz,ut,defect_pair_point w ra na rb rc,?_⟩
  intro x y xy
  obtain ⟨mir,compact⟩ := pair_compact_iff w pin k' ra na xy
  obtain ⟨trace,spread,alt⟩ := mirror_projection_test w pin k' mir
  have hit := compact.trans crit
  have ac : ProjectorsCommute Q e o true (e,x) (e,y) ↔ hs_pair Q e o true e x e y o ∨
      (am_star Q e o z z ∧ am_star Q e o t t) :=
    alt.trans ⟨fun h => h.imp (fun h => h) hit.mp,fun h => h.imp (fun h => h) hit.mpr⟩
  refine ⟨trace.trans hit,spread,ac,?_⟩
  intro u r g yu uu rg pg
  exact ⟨fun h => (ac.mp h).resolve_left (short_mirror w ee nn yu uu rg pg),
    fun h => ac.mpr (.inr h)⟩

theorem defect_projector_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ DefectProjectorLaws Q e o f i K L ∧
      hs_member K L (DefectProjectorLaws Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := defect_projector_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem defect_projector_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ DefectProjectorLaws Q e o f i K L ∧
      hs_member K L (DefectProjectorLaws Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,defect_projector_from_datum h⟩

#print axioms DefectProjectorLaws
#print axioms defect_projector_laws
#print axioms defect_projector_from_datum
#print axioms defect_projector_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
