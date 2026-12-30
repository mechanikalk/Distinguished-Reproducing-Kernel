import BSimReturn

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

/-- A retained cell cannot come from the identical selected sign. -/
theorem blf_unmarked (w : rw_marked Q e o f M D P)
    (loss : BOrLoss Q e o A B h F G c p a n)
    (nm : IntrinsicSum Q n e m) (cell : BVCell Q e o p x y m) : ¬ F x y := by
  obtain ⟨_,_,_,_,_,t,_,_,_,_,_,_,_,nt,_,seen,_⟩ := loss
  intro hit
  exact seen.2.2.2.2 ⟨x,y,hit,bv_cell_move w cell am_refl am_refl
    ((an_group w).single nm nt)⟩

/-- Fix a nonempty observation. Every fixed finite list of positions
    outside the old span misses both retained signs at arbitrarily
    large unmasked primes, on the original grid after F. -/
theorem blf_escape (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (list : BVList Q e o A B i F) (cx : C x)
    (range : BSimRange Q e o A B h F G b l t s x y z)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (bl : Within Q e o b l) :
    ∀ r H, BVList Q e o A B r H → (∀ a b, H a b → ¬ C a) →
      ∀ d, rc_count Q e o d → ∃ p m i j, CountPrime Q e o p ∧ ¬ Within Q e o p d ∧
        ¬ CountDvd Q e o p h ∧ am_mul Q e o p p m ∧
        BVCell Q e o p x y i ∧ BQSeen Q e o (BVLeft Q e o A B p F) m i ∧
        ¬ BVMarked Q e o p H i ∧ BVCell Q e o p x z j ∧
        BQSeen Q e o (BVLeft Q e o A B p F) m j ∧ ¬ BVMarked Q e o p H j := by
  obtain ⟨_,_,_,pt,other,_,_,_,_,_,_,cols⟩ := range
  obtain ⟨_,_,_,_,⟨p,hp,pm⟩,hit⟩ := cols b hb nb (bo_inside w) bl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,nm,uv,cell,neg,_,loss,more⟩ := (hit p hp).2 pm
  rcases bv_miss w pt list with old|first
  · exact (blf_unmarked w more uv neg old).elim
  rcases bv_miss w other list with old|second
  · exact (blf_unmarked w loss nm cell old).elim
  intro r H path outside d hd
  have fresh : BVFresh Q H x := by
    intro a b mark xa
    exact outside a b mark (closed.2.1 x a cx xa)
  obtain ⟨g,hg,ng,all⟩ := count_common_multiple w hd
  obtain ⟨q,_,hq,_,qg,qh,miss,fy,fz,sy,sz⟩ := bv_witness w
    (bv_join w (bv_keep hg ng) (bv_join w (bv_keep ((bu_mask w hA hB).2 h mask).1 nh)
      (bv_join w (bv_avoid w path pt.1 fresh) (bv_join w first (bv_join w second
        (bv_join w (bv_seen w hA hB pt) (bv_seen w hA hB other)))))))
  obtain ⟨m,_,qq⟩ := cd_mul w hq.1 hq.1
  obtain ⟨i,yi,ci,ni,im,read⟩ := sy m qq
  obtain ⟨j,zj,cj,nj,jm,scan⟩ := sz m qq
  exact ⟨q,m,i,j,hq,fun qd => qg (all q hq.1 hq.2.1 qd),qh,qq,yi,
    ⟨ci,ni,im,read,fy i yi⟩,miss y i yi,zj,⟨cj,nj,jm,scan,fz j zj⟩,miss z j zj⟩

#print axioms blf_unmarked
#print axioms blf_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
