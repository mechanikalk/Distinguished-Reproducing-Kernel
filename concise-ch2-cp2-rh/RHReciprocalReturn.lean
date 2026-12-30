import RHReciprocalProjector
import RHReciprocalDeletion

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

/-- Recover the marked primes, two paired deletions with the same
    reference coefficients, and the test on the original tables.
    A,C are arbitrary nonzero reference coefficients. U,R are arbitrary
    nonzero first roots. Both other roots and both shifts are constructed. -/
def ReciprocalLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  DefectProjectorLaws Q e o f i K L ∧
  ∃ p k n m j t, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i k ∧
    IntrinsicSum Q n n j ∧ IntrinsicSum Q j e m ∧ IntrinsicSum Q n e t ∧
    PrimeEquation Q e o i p ∧ PrimeEquation Q e o i k ∧
    NormAt Q e o p n ∧ NormAt Q e o k m ∧
    ∀ A C U R, Aligned Q e A → ¬ SameRow Q A o → Aligned Q e C → ¬ SameRow Q C o →
      Aligned Q e U → ¬ SameRow Q U o → Aligned Q e R → ¬ SameRow Q R o →
      ∃ W V B H Y Z S F G J T a b c d x y,
        am_mul Q e o A C W ∧ ¬ SameRow Q W o ∧
        SplitDeletion Q e o n A C W U V B H Y Z ∧
        SplitDeletion Q e o m A C W R S F G J T ∧
        am_mul Q e o a p U ∧ am_mul Q e o b k R ∧
        (∃ l, am_star Q e o V l ∧ am_mul Q e o c p l) ∧
        (∃ l, am_star Q e o S l ∧ am_mul Q e o d k l) ∧
        hp_coords Q e o f (e,a,b) x ∧ hp_coords Q e o f (e,c,d) y ∧
        hs_pair Q e o true e x e y t ∧ ¬ hs_pair Q e o true e x e y o ∧
        (ProjectorsCommute Q e o true (e,x) (e,y) ↔ BracketSpread Q e o f true (e,x) (e,y) o) ∧
        (ProjectorsCommute Q e o true (e,x) (e,y) ↔
          CarrierTrace Q e o f (Chain (Projector Q e o true (e,x)) (Projector Q e o true (e,y))) e) ∧
        (ProjectorsCommute Q e o true (e,x) (e,y) ↔ am_star Q e o U V ∧ am_star Q e o R S) ∧
        (ProjectorsCommute Q e o true (e,x) (e,y) ↔
          hs_central K (DeletionAction Q e o p A B) ∧ hs_central K (DeletionAction Q e o k A F)) ∧
        (ProjectorsCommute Q e o true (e,x) (e,y) ↔
          hs_central L (DeletionAction Q e o p C H) ∧ hs_central L (DeletionAction Q e o k C G))

theorem reciprocal_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : ReciprocalLaws Q e o f i K L := by
  obtain ⟨p,k,n,m,j,ei,two,ni,four,five,hp,hk,pn,km,_⟩ := two_five w pin hi
  obtain ⟨t,three⟩ := (an_group w).reversible.toProbeSum.total n e
  refine ⟨defect_projector_laws w pin k' l' hi,p,k,n,m,j,t,ei,two,ni,four,five,three,hp,hk,pn,km,?_⟩
  intro A C U R ra na rc nc ru nu rr nr
  obtain ⟨W,ac,_⟩ := am_total w ra C
  obtain ⟨V,B,H,Y,Z,first,bk,hl⟩ := reciprocal_deletion w pin k' l' hp.2.1 pn na nc rc ac ru nu
  obtain ⟨S,F,G,J,T,second,fk,gl⟩ := reciprocal_deletion w pin k' l' hk.2.1 km na nc rc ac rr nr
  have nn := fun h => hp.2.1 ((norm_zero w pn).mp h)
  have mm := fun h => hk.2.1 ((norm_zero w km).mp h)
  obtain ⟨a,b,c,d,x,y,ap,ek,cp,dk,ax,cy,hit,live,spread,trace,crit⟩ :=
    reciprocal_projectors w pin two three nn mm pn km first.1 second.1 first.2.1.1 second.2.1.1
  exact ⟨W,V,B,H,Y,Z,S,F,G,J,T,a,b,c,d,x,y,ac,aq_live w ac na nc,first,second,
    ap,ek,cp,dk,ax,cy,hit,live,spread,trace,crit,
    crit.trans ⟨fun h => ⟨bk.mpr h.1,fk.mpr h.2⟩,fun h => ⟨bk.mp h.1,fk.mp h.2⟩⟩,
    crit.trans ⟨fun h => ⟨hl.mpr h.1,gl.mpr h.2⟩,fun h => ⟨hl.mp h.1,gl.mp h.2⟩⟩⟩

theorem reciprocal_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ ReciprocalLaws Q e o f i K L ∧
      hs_member K L (ReciprocalLaws Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := reciprocal_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem reciprocal_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ ReciprocalLaws Q e o f i K L ∧
      hs_member K L (ReciprocalLaws Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,reciprocal_from_datum h⟩

#print axioms ReciprocalLaws
#print axioms reciprocal_laws
#print axioms reciprocal_from_datum
#print axioms reciprocal_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
