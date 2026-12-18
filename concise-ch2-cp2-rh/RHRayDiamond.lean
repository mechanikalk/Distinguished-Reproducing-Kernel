import RHCoefficientRay
import RHJointDefect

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
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}
variable {A' B' C' E' F' G' : X × X × X} {a' b' c' d' i' j' k' l' : X}

/-- A single compact comparison tests both labelled defects. Passing
    to sum and trace alone can also exchange the two one-step readings. -/
def RayDiamond (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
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
        (r = o ↔ am_star Q e o z z ∧ am_star Q e o t t) ∧
        IntrinsicSum Q n z j ∧ IntrinsicSum Q j e A ∧ IntrinsicSum Q m t k ∧ IntrinsicSum Q k e B ∧
        am_mul Q e o B A J ∧ IntrinsicSum Q n m N ∧ IntrinsicSum Q T N J ∧ IntrinsicSum Q A B s ∧
        LocalOffset Q e o (Gaussian Q e o i) K L z t p g m T ∧
        LocalOffset Q e o (Gaussian Q e o i) K L t z q g n T ∧
        ((am_star Q e o s s ∧ am_star Q e o T T) ↔ r = o ∨ am_star Q e o A B)

theorem ray_diamond (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : RayDiamond Q e o f i K L := by
  obtain ⟨_,p,q,n,m,d,g,ei,two,ni,four,five,hp,hq,pn,qm,qp,apart,diamond⟩ :=
    two_five_laws w pin hi (S:=Gaussian Q e o i) (fun _ => Iff.rfl) k' l'
  have pos : ro_positive Q e o n :=
    ⟨ro_diag w (norm_pair_axis w pn),fun h => hp.2.1 ((norm_zero w pn).mp h)⟩
  have pos' : ro_positive Q e o m :=
    ⟨ro_diag w (norm_pair_axis w qm),fun h => hq.2.1 ((norm_zero w qm).mp h)⟩
  refine ⟨p,q,n,m,d,g,ei,two,ni,four,five,hp,hq,pn,qm,qp,apart,?_⟩
  intro a b c ra na rb rc
  obtain ⟨z,t,r,rz,rt,hz,ht,uz,ut,read,det,eq⟩ := coefficient_ray w pin k' l' pos pos' ra na rb rc
  obtain ⟨j,k,A,B,J,N,T,s,nz,ja,mt,kb,ba,nm,tr,sum,left,right,real⟩ := diamond z t rz rt
  exact ⟨z,t,r,j,k,A,B,J,N,T,s,hz,ht,uz,ut,read,det,eq,nz,ja,mt,kb,ba,nm,tr,sum,left,right,
    real.trans ⟨fun h => h.elim (fun fixed => .inl (eq.mpr fixed)) Or.inr,
      fun h => h.elim (fun zero => .inl (eq.mp zero)) Or.inr⟩⟩

theorem ray_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      ReversalLaws Q e o f K L ∧ RayDiamond Q e o f i K L ∧
      hs_member K L (ReversalLaws Q e o f K L ∧ RayDiamond Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have rev := reversal_laws w pin k' l'
  have dia := ray_diamond w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,rev,dia,(hs_member_rule sol _).mp ⟨rev,dia⟩⟩

theorem ray_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      ReversalLaws Q e o f K L ∧ RayDiamond Q e o f i K L ∧
      hs_member K L (ReversalLaws Q e o f K L ∧ RayDiamond Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,ray_from_datum h⟩

#print axioms RayDiamond
#print axioms ray_diamond
#print axioms ray_from_datum
#print axioms ray_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
