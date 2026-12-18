import RHIntervalRoots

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

variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The two nonnegative excesses cannot cancel. -/
theorem interval_joint_excess (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (ee : IntrinsicSum Q e e n)
    (first : ∃ g, IntrinsicSum Q e g l ∧ ro_real_square Q e o g)
    (second : ∃ g, IntrinsicSum Q e g h ∧ ro_real_square Q e o g) :
    ∃ a b, IntrinsicSum Q l h a ∧ IntrinsicSum Q n b a ∧
      ro_real_square Q e o b ∧ (b = o ↔ l = e ∧ h = e) := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨u,eu,pu⟩ := first
  obtain ⟨v,ev,pv⟩ := second
  obtain ⟨a,lh⟩ := group.reversible.toProbeSum.total l h
  obtain ⟨b,uv⟩ := group.reversible.toProbeSum.total u v
  refine ⟨a,b,lh,raq_medial w eu ev ee uv lh,ro_add w pu pv uv,?_,?_⟩
  · intro eq
    cases eq
    obtain ⟨uo,vo⟩ := ro_proper w pu pv uv
    exact ⟨pin (rw_exact pin am_unit) (am_rev ((rc_add_zero w uo).mp eu)),
      pin (rw_exact pin am_unit) (am_rev ((rc_add_zero w vo).mp ev))⟩
  rintro ⟨le,he⟩
  cases le
  cases he
  have uo := group.cancel eu (zero e).2 am_refl
  have vo := group.cancel ev (zero e).2 am_refl
  exact pin (rw_exact pin (am_null w)) (group.single ((ag_rows w uo vo am_refl).mp uv) (zero o).1)

/-- For any reference and pair of deleted coefficients the two
    readings exist. Every ordering of their reconstructed roots gives
    the same self-adjointness and contractivity tests. -/
def IntervalLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  DeletionOperatorLaws Q e o f i K L ∧
  (∀ n s, Aligned Q e n → Aligned Q e s →
    ∃ u v, Aligned Q e v ∧ IntrinsicSum Q u v s ∧ am_mul Q e o u v n) ∧
  ∃ p k n m j t, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i k ∧
    IntrinsicSum Q n n j ∧ IntrinsicSum Q j e m ∧ IntrinsicSum Q n e t ∧
    PrimeEquation Q e o i p ∧ PrimeEquation Q e o i k ∧
    NormAt Q e o p n ∧ NormAt Q e o k m ∧
    ∀ W Y Z, Aligned Q e W → ¬ SameRow Q W o → Aligned Q e Y → Aligned Q e Z →
      ∃ l h A B, CoefficientResult Q e o n W Y l ∧ CoefficientResult Q e o m W Z h ∧
        IntrinsicSum Q l h A ∧ IntrinsicSum Q n B A ∧ ro_real_square Q e o B ∧
        (B = o ↔ l = e ∧ h = e) ∧
        ∀ U V R S z w, CoefficientShift Q e o n W Y z → Aligned Q e V → SplitAt Q e o n z U V →
          CoefficientShift Q e o m W Z w → Aligned Q e S → SplitAt Q e o m w R S →
          ∃ a b c d x y, am_mul Q e o a p U ∧ am_mul Q e o b k R ∧
            (∃ j, am_star Q e o V j ∧ am_mul Q e o c p j) ∧
            (∃ j, am_star Q e o S j ∧ am_mul Q e o d k j) ∧
            hp_coords Q e o f (e,a,b) x ∧ hp_coords Q e o f (e,c,d) y ∧
            hs_pair Q e o true e x e y t ∧ ¬ hs_pair Q e o true e x e y o ∧
            let T := Oblique Q e o true (e,x) (e,y)
            (FormAdjoint Q e o true T T ↔ B = o) ∧
            (Contractive Q e o T ↔ B = o) ∧
            (ProjectorsCommute Q e o true (e,x) (e,y) ↔ B = o)

theorem interval_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : IntervalLaws Q e o f i K L := by
  have full := deletion_operator_laws w pin k' l' hi
  obtain ⟨_,p,k,n,m,j,t,ei,two,ni,four,five,three,hp,hk,pn,km,_⟩ := full.2.1
  have nn : ro_positive Q e o n :=
    ⟨ro_diag w (norm_pair_axis w pn),fun h => hp.2.1 ((norm_zero w pn).mp h)⟩
  have mm : ro_positive Q e o m :=
    ⟨ro_diag w (norm_pair_axis w km),fun h => hk.2.1 ((norm_zero w km).mp h)⟩
  refine ⟨full,fun _ _ => interval_roots w,p,k,n,m,j,t,ei,two,ni,four,five,three,hp,hk,pn,km,?_⟩
  intro W Y Z rw nw ry rz
  obtain ⟨l,left⟩ := interval_coefficient w pin k' l' nn rw nw ry
  obtain ⟨h,right⟩ := interval_coefficient w pin k' l' mm rw nw rz
  obtain ⟨A,B,lh,nb,sq,unit⟩ := interval_joint_excess w pin two left.2.2.1 right.2.2.1
  refine ⟨l,h,A,B,left,right,lh,nb,sq,unit,?_⟩
  intro U V R S z q first rv uv second rs sr
  have one := (left.2.2.2.2 z U V first rv uv).2
  have other := (right.2.2.2.2 q R S second rs sr).2
  obtain ⟨a,b,c,d,x,y,ap,bk,cp,dk,ax,cy,xy,live,_,_,crit⟩ :=
    reciprocal_projectors w pin two three nn.2 mm.2 pn km rv rs uv.1 sr.1
  obtain ⟨_,adj,bound⟩ := oblique_unit_iff w pin live
  have pair : am_star Q e o U V ∧ am_star Q e o R S ↔ l = e ∧ h = e :=
    ⟨fun h => ⟨one.mpr h.1,other.mpr h.2⟩,fun h => ⟨one.mp h.1,other.mp h.2⟩⟩
  have test := crit.trans (pair.trans unit.symm)
  exact ⟨a,b,c,d,x,y,ap,bk,cp,dk,ax,cy,xy,live,adj.trans test,bound.trans test,test⟩

theorem interval_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ IntervalLaws Q e o f i K L ∧
      hs_member K L (IntervalLaws Q e o f i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have laws := interval_laws w pin k' l' hi
  exact ⟨e,o,f,i,K,L,ra_origin w,hi,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

theorem interval_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o f i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧ IntervalLaws Q e o f i K L ∧
      hs_member K L (IntervalLaws Q e o f i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,interval_from_datum h⟩

#print axioms interval_joint_excess
#print axioms IntervalLaws
#print axioms interval_laws
#print axioms interval_from_datum
#print axioms interval_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
