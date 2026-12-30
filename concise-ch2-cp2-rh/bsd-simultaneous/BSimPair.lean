import BAmReturn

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

/-- For a prime beyond twice the endpoint, both signs give losses
    on the same column. The second ordinate lies past the endpoint.
    The exclusion of earlier marks only refers to the first ordinate. -/
theorem bsim_cells (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (unit : G e e)
    (hp : CountPrime Q e o p) (col : BSpColumn Q e o A B h i F G p)
    (hl : rc_count Q e o l) (ll : IntrinsicSum Q l l b) (pb : ¬ Within Q e o p b)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (cl : Within Q e o c l)
    (away : ∀ a y, F a y → ¬ BVAt Q e o p y c ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c)
    (pt : BUPoint Q e o A B x y) (other : BUPoint Q e o A B x z)
    (neg : IntrinsicSum Q y z o) (zc : BVAt Q e o p z c)
    (ha : rc_count Q e o a) (ap : Smaller Q e o a p) (xa : BVAt Q e o p x a) :
    ∃ a r n m₁ i₁ j₁, Smaller Q e o l r ∧ IntrinsicSum Q c r p ∧
          IntrinsicSum Q n e i₁ ∧ IntrinsicSum Q m₁ e j₁ ∧
          BVCell Q e o p x z i₁ ∧ BVCell Q e o p x y j₁ ∧ ¬ SameRow Q i₁ j₁ ∧
          BOrLoss Q e o A B h F G c p a n ∧ BOrLoss Q e o A B h F G r p a m₁ := by
  have cp := (bds_bound w (.inl hp.1) hc).resolve_right (fun pc =>
    pb (within_trans w (within_trans w pc cl) ⟨l,hl,ll⟩))
  obtain ⟨r,hr,_,cr⟩ := id cp
  have rp : Smaller Q e o r p := ⟨c,hc,nc,an_swap w cr⟩
  have lr := (bds_bound w (.inl hr) hl).resolve_right (fun rl =>
    pb (bds_harmonic_add w cl rl cr ll))
  have np : BVNull Q e o p p := ⟨e,e,p,count_one w,
    fun hit => bp_odd_one w hp (bhc_signed hit),.inl (count_one w),
    am_one_left,am_one_right w (cd_axis w hp.1)⟩
  obtain ⟨v,pv⟩ := (an_group w).reversible.onto p o
  have op : BVAt Q e o p o p :=
    ⟨v,pv,bv_null_diff w hp np (bv_blank w (bv_equal w hp am_refl)) pv⟩
  have yr := bv_diff w hp zc op (an_swap w neg) cr
  obtain ⟨s,_,pp⟩ := cd_mul w hp.1 hp.1
  have grid := (bq_grid w hp.1 hp.2.1 pp).2
  obtain ⟨j,_,_,_,atC,_⟩ := grid a c ha hc ap cp
  obtain ⟨k,_,_,_,atR,_⟩ := grid a r ha hr ap rp
  have left : BVCell Q e o p x z j := ⟨a,c,atC,ap,cp,xa,zc⟩
  have right : BVCell Q e o p x y k := ⟨a,r,atR,ap,rp,xa,yr⟩
  have diff : ¬ SameRow Q j k := by
    intro jk
    have eq := (bq_cell_unique w hp.1 atC atR jk).2
    obtain ⟨d,hd,cd⟩ := cl
    exact read_no_back w lr ⟨d,hd,(ag_rows w eq am_refl am_refl).mp cd⟩
  have missC : ¬ BVMarked Q e o p F j := by
    rintro ⟨u,v,uv,_,_,cell,_,_,_,atV⟩
    have eq := (bq_cell_unique w hp.1 cell atC am_refl).2
    exact (away u v uv).1 (bv_at_move w atV am_refl eq)
  have missR : ¬ BVMarked Q e o p F k := by
    rintro ⟨u,v,uv,_,_,cell,_,_,_,atV⟩
    have eq := (bq_cell_unique w hp.1 cell atR am_refl).2
    obtain ⟨d,vd,_⟩ := (an_group w).inverse v
    exact (away u v uv).2 d vd (bv_diff w hp (bv_at_move w atV am_refl eq) op vd (an_swap w cr))
  obtain ⟨n,nj,div⟩ := atC
  obtain ⟨m,mk,alt⟩ := atR
  exact ⟨a,r,n,m,j,k,lr,cr,nj,mk,left,right,diff,
    bor_loss w data unit hp col nj div cp ⟨bv_hit w hA hB hp other left,missC⟩,
    bor_loss w data unit hp col mk alt rp ⟨bv_hit w hA hB hp pt right,missR⟩⟩

#print axioms bsim_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
