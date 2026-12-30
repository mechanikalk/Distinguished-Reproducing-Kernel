import BIcCorners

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- If an insertion doubles the number of corners, the number
    of remaining affine cells drops by the old number of corners.
    No choice of signs, representatives or weights can change the trace. -/
theorem bic_balance (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (two : IntrinsicSum Q e e q) (ij : IntrinsicSum Q i e j)
    (old : rpow_at Q e o q i l) (more : rpow_at Q e o q j k)
    (hp : CountPrime Q e o p)
    (first : BCuGrid Q e o A B h l R p) (second : BCuGrid Q e o A B h k S p) :
    (∃ m n c d r s, am_mul Q e o p p m ∧ am_mul Q e o p p n ∧
      CountRead Q e o (BVLeft Q e o A B p R) m c r ∧
      CountRead Q e o (BVLeft Q e o A B p S) n d s ∧ IntrinsicSum Q d l c) ∧
    ∀ a, (BCuTrace Q e o A B l R p a ↔ BCuTrace Q e o A B k S p a) ∧
      (BCuTrace Q e o A B k S p a ↔ BUCoeff Q e o A B h p a) := by
  obtain ⟨keep,m,c,r,N,pm,left,grid,cn,_⟩ := first
  obtain ⟨_,n,d,s,J,pn,right,other,dj,_⟩ := second
  obtain ⟨_,_,_,unique⟩ := bu_count w hA hB hp
  have jn := am_trans (am_rev (unique p J am_refl other)) (unique p N am_refl grid)
  have ll := (ri_double w two).mp ((rpow_step w old ij).mp more)
  obtain ⟨x,dl⟩ := (an_group w).reversible.toProbeSum.total d l
  have xc := (an_group w).cancel (an_swap w (defect_assoc w dl ll dj)) (an_swap w cn) jn
  refine ⟨⟨m,n,c,d,r,s,pm,pn,left,right,(ag_rows w am_refl am_refl xc).mp dl⟩,?_⟩
  intro a
  have past := bcu_trace (a:=a) w hA hB hh hp keep pm left grid cn
  have now := bcu_trace (a:=a) w hA hB hh hp keep pn right other dj
  exact ⟨past.trans now.symm,now⟩

#print axioms bic_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
