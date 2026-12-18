import RHWeakLabel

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
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- For both uniquely constructed shifts, a single weak comparison
    has exactly the same force as individual self-adjointness. -/
def DefectBound (Q : X → X → Prop) (e o f : X) (K : X → X → X → Prop) :=
  ∃ n d m, IntrinsicSum Q e e n ∧ IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧
    ∀ a b c, Aligned Q e a → ¬ SameRow Q a o → Aligned Q e b → Aligned Q e c →
      ∃ z t, CoefficientShift Q e o n a b z ∧ CoefficientShift Q e o m a c t ∧
        (∀ u, CoefficientShift Q e o n a b u → u = z) ∧
        (∀ v, CoefficientShift Q e o m a c v → v = t) ∧
        (WeakLabel Q e o f K a b c ↔ CompactLabel Q e o f K a b c) ∧
        (WeakLabel Q e o f K a b c ↔ MirrorInsertion Q e o f a b c) ∧
        (WeakLabel Q e o f K a b c ↔ am_star Q e o z z ∧ am_star Q e o t t)

theorem defect_bound (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : DefectBound Q e o f K := by
  obtain ⟨_,n,d,m,two,four,five,all⟩ := label_laws w pin k' l' hi
  refine ⟨n,d,m,two,four,five,?_⟩
  intro a b c ra na rb rc
  obtain ⟨z,t,za,ta,uz,ut,ins,eq⟩ := all a b c ra na rb rc
  have hit := weak_label_iff (a:=a) (b:=b) (c:=c) w pin k'
  exact ⟨z,t,za,ta,uz,ut,hit,hit.trans ins,hit.trans eq⟩

theorem bound_examples (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    WeakLabel Q e o f K e e e ∧ ∃ i, Turn Q e o i ∧ ¬ WeakLabel Q e o f K e e i := by
  obtain ⟨one,i,q,hi,other,ne⟩ := mirror_examples w pin k' l'
  exact ⟨(weak_label_iff w pin k').mpr ((label_iff w pin k' (am_one_live w) one).mpr rfl),
    i,hi,fun h => ne ((label_iff w pin k' (am_one_live w) other).mp ((weak_label_iff w pin k').mp h))⟩

theorem defect_bound_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ BoundLaws Q e o K L ∧ DefectBound Q e o f K ∧
      WeakLabel Q e o f K e e e ∧ (∃ i, Turn Q e o i ∧ ¬ WeakLabel Q e o f K e e i) ∧
      hs_member K L (BoundLaws Q e o K L ∧ DefectBound Q e o f K) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have base := bound_laws w pin k' l'
  have test := defect_bound w pin k' l' hi
  obtain ⟨one,other⟩ := bound_examples w pin k' l'
  exact ⟨e,o,f,K,L,ra_origin w,hs_at_pair sol pin,base,test,one,other,
    (hs_member_rule sol _).mp ⟨base,test⟩⟩

theorem defect_bound_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f K L, Origin Q o ∧ hs_shared Q e K L ∧ BoundLaws Q e o K L ∧ DefectBound Q e o f K ∧
      WeakLabel Q e o f K e e e ∧ (∃ i, Turn Q e o i ∧ ¬ WeakLabel Q e o f K e e i) ∧
      hs_member K L (BoundLaws Q e o K L ∧ DefectBound Q e o f K) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,defect_bound_from_datum h⟩

#print axioms DefectBound
#print axioms defect_bound
#print axioms bound_examples
#print axioms defect_bound_from_datum
#print axioms defect_bound_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
