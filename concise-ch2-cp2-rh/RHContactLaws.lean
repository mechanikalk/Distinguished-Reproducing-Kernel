import RHContactExamples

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
variable {A B C E F G H I J S T U V W Y Z : X}

/-- The mixed partner and the simultaneous test at the two selected
    primes. No comparison of readings or surviving contact is an input. -/
def ContactLaws (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop) : Prop :=
  (∀ p n A B, ¬ SameRow Q p o → NormAt Q e o p n →
    Aligned Q e A → ¬ SameRow Q A o → Aligned Q e B → ¬ SameRow Q B A →
    ReflectionLaws Q e o p n A B K L) ∧
  ∃ p q n m d b k, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
    IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧ PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q m ∧ am_mul Q e o p q b ∧
    am_mul Q e o n m k ∧ NormAt Q e o b k ∧
    ∀ A, Aligned Q e A → ¬ SameRow Q A o →
      ReflectionExamples Q e o p A K L ∧ ReflectionExamples Q e o q A K L ∧
      ∀ B C, Aligned Q e B → ¬ SameRow Q B A → Aligned Q e C → ¬ SameRow Q C A →
      ∃ u v E j F a c g s t h B' C', DeletionSquare Q e o A u v B C E j ∧ IntrinsicSum Q F j A ∧
        am_mul Q e o a c g ∧
        (∀ x y, DeletionAction Q e o p A B x y ↔ am_mul Q e o a x y) ∧
        (∀ x y, DeletionAction Q e o q A C x y ↔ am_mul Q e o c x y) ∧
        (∀ x y, DeletionAction Q e o b A F x y ↔ am_mul Q e o g x y) ∧
        ReciprocalRead Q e o a s ∧ ReciprocalRead Q e o c t ∧ ReciprocalRead Q e o g h ∧
        Aligned Q e B' ∧ Aligned Q e C' ∧ Reflects Q e o p A B B' ∧ Reflects Q e o q A C C' ∧
        MixedTransport Q (DeletionAction Q e o p A B) (DeletionAction Q e o p A B') K L ∧
        MixedTransport Q (DeletionAction Q e o q A C) (DeletionAction Q e o q A C') K L ∧
        ((∃ r, K s e r ∧ K t e r ∧ K h e r) ↔ B=B' ∧ C=C') ∧
        (CommonContact Q (DeletionAction Q e o p A B) (DeletionAction Q e o q A C)
          (DeletionAction Q e o b A F) ↔ B=B' ∧ C=C')

theorem contact_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : ContactLaws Q e o i K L := by
  obtain ⟨_,p,q,n,m,d,b,k,ei,two,ni,four,five,hp,hq,pn,qm,pq,nm,bk,_,all⟩ := read_laws w pin k' l' hi
  refine ⟨fun _ _ _ _ => reflection_laws w pin k' l',p,q,n,m,d,b,k,ei,two,ni,four,five,hp,hq,
    pn,qm,pq,nm,bk,?_⟩
  intro A rA nA
  refine ⟨reflection_examples w pin k' l' hi hp pn rA nA,
    reflection_examples w pin k' l' hi hq qm rA nA,?_⟩
  intro B C rB dB rC dC
  obtain ⟨u,v,_,E,j,F,_,a,c,g,s,t,h,sq,_,_,_,_,_,fj,_,cv,_,ac,left,right,both,sa,tc,hg,labels⟩ :=
    all A B C rA nA rB dB rC dC
  obtain ⟨B',_,_,_,_,_,rb,_,_,_,_,_,_,_,bb,_,_,_,first,_,_,_,bf⟩ :=
    reflection_laws w pin k' l' hp.2.1 pn rA nA rB dB
  obtain ⟨C',_,_,_,_,_,rc,_,_,_,_,_,_,_,cc,_,_,_,second,_,_,_,cf⟩ :=
    reflection_laws w pin k' l' hq.2.1 qm rA nA rC dC
  have common := common_contact_iff w pin k' l' (ad_axis w cv.1) ac left right both
  have fixed := and_congr bf.symm cf.symm
  exact ⟨u,v,E,j,F,a,c,g,s,t,h,B',C',sq,fj,ac,left,right,both,(sa s).mpr rfl,
    (tc t).mpr rfl,(hg h).mpr rfl,rb,rc,bb,cc,first,second,labels.trans fixed,common.trans fixed⟩

#print axioms contact_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
