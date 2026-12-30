import BQtExchange
import BQtCells
import BQtJump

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

/-- Keep the entire difference of the two grids. At each occupied
    position every representative from S works over the original C. -/
def BQtFace (Q : X → X → Prop) (e o A B h j l k x : X) (C : X → Prop)
    (F G R S : X → X → Prop) (p : X) : Prop :=
  (∃ m c d r s a b, am_mul Q e o p p m ∧
    CountRead Q e o (BVLeft Q e o A B p R) m c r ∧ BARead Q e o A B p S d s ∧
    CountRead Q e o (BQtSide Q e o A B p R S) m a b ∧ SameRow Q a l ∧
    IntrinsicSum Q d l c ∧ IntrinsicSum Q s b r) ∧
  (∀ a, (BCuTrace Q e o A B l R p a ↔ BCuTrace Q e o A B k S p a) ∧
    (BCuTrace Q e o A B k S p a ↔ BUCoeff Q e o A B h p a)) ∧
  ∀ t a b, BQtSide Q e o A B p R S t → S a b → BVCell Q e o p a b t →
    BUPoint Q e o A B a b ∧ BUFree Q e o A B C a ∧ BVFresh Q F a ∧
    BVPick Q e o A B j (BUSpan Q e o A B C a) (BVInsert Q F a b) ∧
    (∀ u, BUSpan Q e o A B C a u ↔ BUSpan Q e o A B C x u) ∧
    BPyStep Q e o A B p F G a b

theorem bqt_face (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (two : IntrinsicSum Q e e q) (ij : IntrinsicSum Q i e j)
    (first : BVPick Q e o A B i C F) (pt : BUPoint Q e o A B x y)
    (free : BUFree Q e o A B C x)
    (cr : BCuCorners Q e o A B i C F R) (rule : BCuDouble Q e o A B x z y R S)
    (marks : BCuList Q e o A B b R) (new : BCuList Q e o A B c S)
    (bl : IntrinsicSum Q b e l) (ck : IntrinsicSum Q c e k)
    (pow : rpow_at Q e o q i l) (pow' : rpow_at Q e o q j k)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVOutside Q e o (BQtFace Q e o A B h j l k x C F G R S) := by
  obtain ⟨chain,list,sub⟩ := bv_forget w first
  have closed := (bu_closed w chain).2
  have hh := ((bu_mask w hA hB).2 h mask).1
  refine bv_map (bv_join w (bv_keep hh nh)
    (bv_join w (bqt_jump w hA hB mask nh path list)
      (bv_join w (bqt_decide w hA hB new)
        (bv_join w (bcu_loss_count w hA hB marks bl) (bcu_loss_count w hA hB new ck))))) ?_
  rintro p hp ⟨keep,jump,test,⟨m,u,v,N,pm,read,grid,sum⟩,n,a,g,J,pn,read',grid',sum'⟩
  have left : BCuGrid Q e o A B h l R p :=
    ⟨keep,m,u,v,N,pm,read,grid,sum,bcu_balance w hA hB mask hp keep grid⟩
  have right : BCuGrid Q e o A B h k S p :=
    ⟨keep,n,a,g,J,pn,read',grid',sum',bcu_balance w hA hB mask hp keep grid'⟩
  obtain ⟨⟨m',n',c',d,r,s,pm',pn',old,now,dl⟩,trace⟩ :=
    bic_balance w hA hB hh two ij pow pow' hp left right
  have other : BARead Q e o A B p S d s := ⟨n',pn',now⟩
  obtain ⟨count,total,side,al,sb⟩ := bqt_cells w rule test pm' old other dl
  refine ⟨⟨m',c',d,r,s,count,total,pm',old,other,side,al,dl,sb⟩,trace,?_⟩
  intro t a' b' place hit cell
  obtain ⟨point,next,miss,same⟩ := bqt_exchange w closed pt free cr rule hit
    (bqt_unmarked w place.1.2 cell)
  have fresh : BVFresh Q F a' := fun u v uv au =>
    miss (closed.2.1 u a' (sub u v uv) (am_rev au))
  refine ⟨point,next,fresh,?_,same,jump a' b' t point cell ?_⟩
  · exact fun _ start step => step i j C F a' b' (first _ start step) ij point next
  rintro ⟨r',s',rs,sc⟩
  exact place.1.2 ⟨r',s',(bcu_inside w cr).1 r' s' rs,sc⟩

#print axioms BQtFace
#print axioms bqt_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
