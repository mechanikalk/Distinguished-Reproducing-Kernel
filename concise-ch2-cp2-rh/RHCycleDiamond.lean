import RHCycleLaws
import RHRayDiamond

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
variable {sign : Bool}
variable {ι : Type} {α β γ δ : ι}
variable {U V Z : ι → ι → X → Prop} {F : (ι → ι → X → Prop) → X → Prop}
variable {A B : ι → X × X} {R : (X × X) → (X × X) → Prop}

/-- Both labelled deletions are tested by inserting the mirror in a
    single closed walk. The unlabelled readings also permit exchange. -/
def CycleDiamond (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  ∃ p q n m d g, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
    IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧
    PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q m ∧ am_mul Q e o q p g ∧
    (∀ x y, PositivePower Q e o n x → PositivePower Q e o m y → ¬ SameRow Q x y) ∧
    ∀ a b c, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → Aligned Q e c →
      ∃ z t r j k A B J N T s,
        CoefficientShift Q e o n a b z ∧ CoefficientShift Q e o m a c t ∧
        (∀ u, CoefficientShift Q e o n a b u → u = z) ∧
        (∀ v, CoefficientShift Q e o m a c v → v = t) ∧
        MirrorReading Q e o f a b c r ∧ (∀ l, MirrorReading Q e o f a b c l → l = r) ∧
        (MirrorInsertion Q e o f a b c ↔ r = o) ∧
        (MirrorInsertion Q e o f a b c ↔ am_star Q e o z z ∧ am_star Q e o t t) ∧
        IntrinsicSum Q n z j ∧ IntrinsicSum Q j e A ∧ IntrinsicSum Q m t k ∧ IntrinsicSum Q k e B ∧
        am_mul Q e o B A J ∧ IntrinsicSum Q n m N ∧ IntrinsicSum Q T N J ∧ IntrinsicSum Q A B s ∧
        LocalOffset Q e o (Gaussian Q e o i) K L z t p g m T ∧
        LocalOffset Q e o (Gaussian Q e o i) K L t z q g n T ∧
        ((am_star Q e o s s ∧ am_star Q e o T T) ↔ MirrorInsertion Q e o f a b c ∨ am_star Q e o A B)

theorem cycle_diamond (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : CycleDiamond Q e o f i K L := by
  obtain ⟨p,q,n,m,d,g,ei,two,ni,four,five,hp,hq,pn,qm,qp,apart,all⟩ :=
    ray_diamond w pin k' l' hi
  refine ⟨p,q,n,m,d,g,ei,two,ni,four,five,hp,hq,pn,qm,qp,apart,?_⟩
  intro a b c ra na rb rc
  obtain ⟨z,t,r,j,k,A,B,J,N,T,s,hz,ht,uz,ut,read,det,eq,nz,ja,mt,kb,ba,nm,tr,sum,left,right,real⟩ :=
    all a b c ra na rb rc
  have insert := insertion_iff w pin na read
  exact ⟨z,t,r,j,k,A,B,J,N,T,s,hz,ht,uz,ut,read,det,insert,insert.trans eq,nz,ja,mt,kb,ba,nm,tr,
    sum,left,right,real.trans ⟨fun h => h.elim (fun z => .inl (insert.mpr z)) Or.inr,
      fun h => h.elim (fun hit => .inl (insert.mp hit)) Or.inr⟩⟩

theorem insertion_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      CycleLaws Q e o f K L ∧ CycleDiamond Q e o f i K L ∧
      hs_member K L (CycleLaws Q e o f K L ∧ CycleDiamond Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have cycles := cycle_laws w pin k' l'
  have dia := cycle_diamond w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,cycles,dia,(hs_member_rule sol _).mp ⟨cycles,dia⟩⟩

theorem insertion_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      CycleLaws Q e o f K L ∧ CycleDiamond Q e o f i K L ∧
      hs_member K L (CycleLaws Q e o f K L ∧ CycleDiamond Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,insertion_from_datum h⟩

#print axioms CycleDiamond
#print axioms cycle_diamond
#print axioms insertion_from_datum
#print axioms insertion_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
