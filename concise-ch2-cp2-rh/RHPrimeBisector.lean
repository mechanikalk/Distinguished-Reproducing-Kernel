import RHIncidenceProduct
import RHContactProduct
import RHReadLaws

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

variable {g h A B C D₀ E F G H I J N R S T U V W Y Z : X}

variable {K L : X → X → X → Prop}

/-- For any two admissible deletion readings, construct the two root
    points and the composite reading. The two incidence comparisons
    together characterize a contact at all three images. -/
def PrimeBisector (Q : X → X → Prop) (e o i : X) (K L : X → X → X → Prop) : Prop :=
  ∃ p q n m d b k h, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ IntrinsicSum Q n i q ∧
    IntrinsicSum Q n n d ∧ IntrinsicSum Q d e m ∧ PrimeEquation Q e o i p ∧ PrimeEquation Q e o i q ∧
    NormAt Q e o p n ∧ NormAt Q e o q m ∧ am_mul Q e o p q b ∧
    am_mul Q e o n m k ∧ NormAt Q e o b k ∧ IntrinsicSum Q e h o ∧ SplitComparison Q e o h n m ∧
    ∀ A B C, Aligned Q e A → ¬ SameRow Q A o → Aligned Q e B → ¬ SameRow Q B A →
      Aligned Q e C → ¬ SameRow Q C A →
      ∃ u v x y w l E j F a c g S T U r s z t,
        DeletionSquare Q e o A u x B C E j ∧ IntrinsicSum Q F j A ∧
        am_mul Q e o u v n ∧ am_mul Q e o x y m ∧ am_star Q e o u w ∧ am_star Q e o x l ∧
        hs_read Q e o true y l e h r s ∧ hs_read Q e o true v w e h z t ∧
        PolarMinimum Q e o y l e h r s ∧ PolarMinimum Q e o v w e h z t ∧
        (BisectorValue Q e o true e h y l v w o ↔ s = t) ∧
        EnergyBisector Q e o h n m v w y l ∧ IncidenceProduct Q e o y l v w s t ∧
        am_mul Q e o a c g ∧
        (∀ X Y, DeletionAction Q e o p A B X Y ↔ am_mul Q e o a X Y) ∧
        (∀ X Y, DeletionAction Q e o q A C X Y ↔ am_mul Q e o c X Y) ∧
        (∀ X Y, DeletionAction Q e o b A F X Y ↔ am_mul Q e o g X Y) ∧
        ReciprocalRead Q e o a S ∧ ReciprocalRead Q e o c T ∧ ReciprocalRead Q e o g U ∧
        ((SamePolar Q e o true y l v w ∧ SamePolar Q e o true y l w v) ↔
          (hs_central K (DeletionAction Q e o p A B) ∧ hs_central L (DeletionAction Q e o p A B)) ∧
          (hs_central K (DeletionAction Q e o q A C) ∧ hs_central L (DeletionAction Q e o q A C))) ∧
        ((∃ r, K S e r ∧ K T e r ∧ K U e r) ↔ s = o ∧ t = o) ∧
        (CommonContact Q (DeletionAction Q e o p A B) (DeletionAction Q e o q A C)
          (DeletionAction Q e o b A F) ↔ s = o ∧ t = o)

theorem prime_bisector (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : PrimeBisector Q e o i K L := by
  obtain ⟨_,p,q,n,m,d,b,k,ei,two,ni,four,five,hp,hq,pn,qm,pq,nm,bk,_,all⟩ :=
    read_laws w pin k' l' hi
  have nn := fun h => hp.2.1 ((norm_zero w pn).mp h)
  have mm := fun h => hq.2.1 ((norm_zero w qm).mp h)
  obtain ⟨h,em,_⟩ := (an_group w).inverse e
  have cmp := split_comparison w pin em ⟨ro_diag w (norm_pair_axis w pn),nn⟩
    ⟨ro_diag w (norm_pair_axis w qm),mm⟩
  refine ⟨p,q,n,m,d,b,k,h,ei,two,ni,four,five,hp,hq,pn,qm,pq,nm,bk,em,cmp,?_⟩
  intro A B C ra na rb db rc dc
  obtain ⟨u,x,_,E,j,F,_,a,c,g,S,T,U,sq,_,_,_,_,_,fj,_,cx,_,ac,left,right,both,sa,tc,ug,labels⟩ :=
    all A B C ra na rb db rc dc
  obtain ⟨_,_,_,_,_,_,br,ct,ur,xt,_⟩ := id sq
  obtain ⟨v,vu⟩ := ap_divide w (ad_axis w ur) (norm_pair_axis w pn).1
    (fun z => na ((am_zero w ur).mpr (.inl z)))
  obtain ⟨y,yx⟩ := ap_divide w (ad_axis w xt) (norm_pair_axis w qm).1
    (fun z => na ((am_zero w xt).mpr (.inl z)))
  have uv := aq_comm w vu (ad_axis w ur)
  have xy := aq_comm w yx (ad_axis w xt)
  obtain ⟨P',l,z,t,r,s,up,xl,one,other,mt,ms,zt,zs,bis,energy,prod⟩ :=
    cmp u v x y (ad_axis w vu) (ad_axis w yx) uv xy
  have ab := (deletion_conjugate w k' l' hp.2.1 pn ra na rb br ur uv).trans zt.symm
  have ac' := (deletion_conjugate w k' l' hq.2.1 qm ra na rc ct xt xy).trans zs.symm
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have ret : ((hs_central K (DeletionAction Q e o p A B) ∧ hs_central L (DeletionAction Q e o p A B)) ∧
      (hs_central K (DeletionAction Q e o q A C) ∧ hs_central L (DeletionAction Q e o q A C))) ↔
      s = o ∧ t = o :=
    ⟨fun r => ⟨ac'.mp r.2.1,ab.mp r.1.1⟩,fun z =>
      ⟨⟨ab.mpr z.2,(hs_central_both sol _).mp (ab.mpr z.2)⟩,
       ⟨ac'.mpr z.1,(hs_central_both sol _).mp (ac'.mpr z.1)⟩⟩⟩
  have common := common_contact_iff w pin k' l' (ad_axis w cx.1) ac left right both
  exact ⟨u,v,x,y,P',l,E,j,F,a,c,g,S,T,U,r,s,z,t,sq,fj,uv,xy,up,xl,other,one,ms,mt,bis,energy,prod,ac,
    left,right,both,(sa S).mpr rfl,(tc T).mpr rfl,(ug U).mpr rfl,
    prod.2.2.symm.trans ret.symm,labels.trans ret,common.trans ret⟩

theorem bisector_test_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      BisectorLaws Q e o ∧ PrimeBisector Q e o i K L ∧
      hs_member K L (BisectorLaws Q e o ∧ PrimeBisector Q e o i K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨i,hi⟩ := turn_exists w
  have bis := bisector_laws w pin
  have test := prime_bisector w pin k' l' hi
  exact ⟨e,o,i,K,L,ra_origin w,hi,hs_at_pair sol pin,bis,test,(hs_member_rule sol _).mp ⟨bis,test⟩⟩

theorem bisector_test_model :
    ∃ X : Type, ∃ Q : X → X → Prop, Concise.ContactInput.datum Q ∧
    ∃ e o i K L, Origin Q o ∧ Turn Q e o i ∧ hs_shared Q e K L ∧
      BisectorLaws Q e o ∧ PrimeBisector Q e o i K L ∧
      hs_member K L (BisectorLaws Q e o ∧ PrimeBisector Q e o i K L) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,h,bisector_test_from_datum h⟩

#print axioms PrimeBisector
#print axioms prime_bisector
#print axioms bisector_test_from_datum
#print axioms bisector_test_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
