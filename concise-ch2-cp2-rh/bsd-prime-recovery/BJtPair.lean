import BJtInduct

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

/-- Only the prime readings on the factors of u affect this divisor. -/
theorem bjt_traces
    (same : ∀ p a, CountPrime Q e o p → CountDvd Q e o p u → (F p a ↔ G p a))
    (meet : BJtMeet Q e o F u v) : BJtMeet Q e o G u v := by
  refine ⟨meet.1,meet.2.1,⟨meet.2.2.1.1,?_⟩,?_⟩
  · intro p a q hp pu ga
    exact meet.2.2.1.2 p a q hp pu ((same p a hp pu).mpr ga)
  rintro n hn ⟨un,all⟩
  refine meet.2.2.2 n hn ⟨un,?_⟩
  intro p a q hp pu fa
  exact all p a q hp pu ((same p a hp pu).mp fa)

/-- Recover the actual last insertion of the chain. Even with that
    insertion fixed, the two cube readings force the same least divisor
    as the original coefficient, simultaneously at all depths. -/
theorem bjt_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hd : rc_count Q e o d) (ds : IntrinsicSum Q d e s)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gap : BMvGap Q e o A B h d s t) (two : IntrinsicSum Q e e q)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (next : BUIndependent Q e o A B j) :
    ∃ C F x y R S l k z, BVPick Q e o A B i C F ∧ BUPoint Q e o A B x y ∧
      BUFree Q e o A B C x ∧ BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) ∧
      IntrinsicSum Q z y o ∧ BCuDouble Q e o A B x z y R S ∧
      BCuCorners Q e o A B i C F R ∧
      BCuCorners Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) S ∧
      rpow_at Q e o q i l ∧ rpow_at Q e o q j k ∧
      ∀ G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BORepeat Q e o (BUCoeff Q e o A B h) j (BODiv Q e o G) ∧
        (∀ b n t, rpow_at Q e o q b n → am_mul Q e o q n t →
          BSgMeet Q e o A B q t C (BODiv Q e o G) x y) ∧
        ∃ r, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ BMvGap Q e o A B h d s r ∧
          (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r →
            BPyStep Q e o A B p F G x y ∧
            (∃ m n c d r s, am_mul Q e o p p m ∧ am_mul Q e o p p n ∧
              CountRead Q e o (BVLeft Q e o A B p R) m c r ∧
              CountRead Q e o (BVLeft Q e o A B p S) n d s ∧ IntrinsicSum Q d l c) ∧
            ∀ a, (BCuTrace Q e o A B l R p a ↔ BCuTrace Q e o A B k S p a) ∧
              (BCuTrace Q e o A B k S p a ↔ BUCoeff Q e o A B h p a)) ∧
          (∀ a, rc_count Q e o a → ∃ u, BIcProduct Q e o r a u) ∧
          ∀ a u, BIcProduct Q e o r a u →
            ∃ v, BJtMeet Q e o (BCuTrace Q e o A B l R) u v ∧
              BJtMeet Q e o (BCuTrace Q e o A B k S) u v ∧
              BJtMeet Q e o (BUCoeff Q e o A B h) u v ∧
              (∀ b, rc_count Q e o b →
                (BOFades Q e o (BFsKeep Q o (CountDvd Q e o v) (BUCoeff Q e o A B h)) b ↔
                  BOFades Q e o (BUCoeff Q e o A B h) b)) ∧
              BJtEstimate Q e o d s a v (BUCoeff Q e o A B h) := by
  obtain ⟨C,x,chain,live,interval⟩ := (bu_advance w hi ij).mp next
  have free := (bu_interval w (bu_closed w chain).2 live).mpr interval
  obtain ⟨y,pt⟩ := live
  obtain ⟨F,first⟩ := bv_pick chain
  have second : BVPick Q e o A B j (BUSpan Q e o A B C x) (BVInsert Q F x y) :=
    fun _ start step => step i j C F x y (first _ start step) ij pt free
  obtain ⟨R,b,l,cr,marks,bl,pow⟩ := bcu_count w hA hB mask nh two first
  have grp := an_group w
  obtain ⟨z,yz⟩ := grp.reversible.onto y o
  have zy := an_swap w yz
  obtain ⟨c,lb⟩ := grp.reversible.toProbeSum.total l b
  obtain ⟨k,ll⟩ := grp.reversible.toProbeSum.total l l
  have closed := (bu_closed w chain).2
  obtain ⟨S,new,rule⟩ := bcu_double w hA hB mask nh closed pt free.1 zy marks
    (bcu_inside w cr).2 bl lb
  have ck := (rc_add_step w bl lb).mp ll
  have pow' := rpow_succ pow ij ((ri_double w two).mpr ll)
  refine ⟨C,F,x,y,R,S,l,k,z,first,pt,free,second,zy,rule,cr,?_,pow,pow',?_⟩
  · exact fun T start more => more i j C F R S x y z (cr T start more) ij pt free zy rule
  intro G path
  refine ⟨bo_more path ij,?_,?_⟩
  · intro b n t pb nt'
    exact (bsg_meet w hA hB mask nh (bo_more path ij) (roc_live w hi ij)
      (bpy_reach w hA hB mask nh two pb nt') chain pt).mp free
  obtain ⟨_,list,sub⟩ := bv_forget w first
  have fresh : BVFresh Q F x := fun a b hit xa =>
    free.1 (closed.2.1 a x (sub a b hit) (am_rev xa))
  obtain ⟨r,hr,nr,all⟩ := bv_join w (bv_keep ht nt)
    (bv_join w (bpy_step w hA hB mask nh list path pt fresh)
      (bv_join w (bcu_loss_count w hA hB marks bl) (bcu_loss_count w hA hB new ck)))
  have old : BMvGap Q e o A B h d s r := fun p hp pr => gap p hp (all p hp pr).1
  have grids : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p r →
      BCuGrid Q e o A B h l R p ∧ BCuGrid Q e o A B h k S p := by
    intro p hp pr
    obtain ⟨_,_,⟨m,u,v,N,pm,read,grid,sum⟩,n,a,g,J,pn,read',grid',sum'⟩ := all p hp pr
    have keep := (old p hp pr).1
    exact ⟨⟨keep,m,u,v,N,pm,read,grid,sum,bcu_balance w hA hB mask hp keep grid⟩,
      ⟨keep,n,a,g,J,pn,read',grid',sum',bcu_balance w hA hB mask hp keep grid'⟩⟩
  have balance := fun p hp pr => bic_balance w hA hB ((bu_mask w hA hB).2 h mask).1
    two ij pow pow' hp (grids p hp pr).1 (grids p hp pr).2
  refine ⟨r,hr,nr,old,fun p hp pr => ⟨(all p hp pr).2.1,balance p hp pr⟩,
    fun _ ha => bic_supply w hr nr ha,?_⟩
  intro a u prod
  obtain ⟨v,least,rest⟩ := bjt_induct w hA hB mask hd ds old prod
  refine ⟨v,bjt_traces ?_ least,bjt_traces ?_ least,least,rest⟩
  · intro p b hp pu
    obtain ⟨left,right⟩ := (balance p hp (bic_avoids w prod p hp pu)).2 b
    exact (left.trans right).symm
  intro p b hp pu
  exact ((balance p hp (bic_avoids w prod p hp pu)).2 b).2.symm

#print axioms bjt_traces
#print axioms bjt_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
