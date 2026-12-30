import BSimSupply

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

/-- Test just the first ordinate of each interval and only at
    the actual cell of the strict replacement. At a free step the
    same cutoff must work for every such choice. -/
theorem bsim_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (list : BVList Q e o A B i F)
    (old : BUClosed Q e o A B C)
    (live : BULive Q e o A B u) (free : BUFree Q e o A B C u) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔
    ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ c l t s x y z, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → Within Q e o c l →
      BUSpan Q e o A B C u x → BUFree Q e o A B C x → ¬ BUSpan Q e o A B C x u →
      BSimRange Q e o A B h F G c l t s x y z →
      ∀ p a n m v, CountPrime Q e o p → BVAt Q e o p z c →
        IntrinsicSum Q n e m → BVCell Q e o p x z m →
        BOrLoss Q e o A B h F G c p a n → BKAt Q e o (BODiv Q e o G) n p v →
        ∀ v₁ v₂ n₁, am_mul Q e o p v v₁ → am_mul Q e o k v₁ v₂ →
          am_mul Q e o n n n₁ → Box Q e o v₂ n₁ := by
  have next := bo_more path ij
  have same := bor_criterion w hA hB mask nh path list next
  constructor
  · intro fade k hk nk
    obtain ⟨b,hb,upper⟩ := same.2.mp fade k hk nk
    refine ⟨b,hb,?_⟩
    intro c l t s x y z hc nc bc _ _ _ _ _ p a n m v hp _ _ _ loss obs u₁ u₂ r pv ku nn
    exact upper c p a n v u₁ u₂ r hc nc bc hp.1 hp.2.1 loss.2.2.1 loss.2.2.2.1 obs pv ku nn
  intro all
  apply same.1.mpr
  intro k hk nk
  obtain ⟨d,hd,each⟩ := all k hk nk
  obtain ⟨a,ha,supply⟩ := bsim_supply w hA hB mask nh path list old live free
  obtain ⟨b,hb,both⟩ := bb_middle_after w ha hd
  refine ⟨b,hb,?_⟩
  intro c hc nc bc
  obtain ⟨ac,dc,_⟩ := both c bc
  obtain ⟨s,x,y,z,_,ux,fx,no,range⟩ := supply c c c ac hc hc
  have pass := each c c c s x y z hc nc dc (bo_inside w) ux fx no range
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,atC⟩ := range
  obtain ⟨_,_,_,_,⟨p,hp,pm⟩,cols⟩ := atC c hc nc (bo_inside w) (bo_inside w)
  obtain ⟨_,_,_,a,r,n,_,m,_,_,_,nm,_,cell,_,_,loss,_⟩ := (cols p hp).2 pm
  have data := (bo_layer w (bu_reading w hA hB mask).1 next).2
  obtain ⟨v,obs⟩ := (bk_at_data w data loss.2.2.1).1 p hp.1 hp.2.1
  obtain ⟨V,pv,_⟩ := am_total w (cd_axis w hp.1) v
  obtain ⟨W,kV,_⟩ := am_total w (cd_axis w hk) V
  obtain ⟨N,_,nn⟩ := cd_mul w loss.2.2.1 loss.2.2.1
  exact ⟨p,a,n,v,V,W,N,loss,obs,pv,kV,nn,
    pass p a n m v hp ((cols p hp).1.mp pm) nm cell loss obs V W N pv kV nn⟩

#print axioms bsim_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
