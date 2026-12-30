import BPtGap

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

/-- A retained prime can see the two positions even when the
    specified ordinate has only a local lift. Use the same cubic
    error for the two signs and exclude the same previous marks. -/
theorem bpt_local (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (unit : G e e)
    (hp : CountPrime Q e o p) (col : BSpColumn Q e o A B h i F G p)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cc : IntrinsicSum Q c c b) (pb : ¬ Within Q e o p b)
    (away : ∀ a y, F a y → ¬ BVAt Q e o p y c ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c)
    (hx : Whole Q e o x) (err : BUError Q e o A B x c v) (null : BVNull Q e o p v) :
    ∃ a n d, BPtGap Q e o A B h F G c p a n d := by
  have cp := (bds_bound w (.inl hp.1) hc).resolve_right
    (fun pc => pb (within_trans w pc ⟨c,hc,cc⟩))
  obtain ⟨r,hr,_,cr⟩ := id cp
  have rp : Smaller Q e o r p := ⟨c,hc,nc,an_swap w cr⟩
  have lt := (bds_bound w (.inl hr) hc).resolve_right
    (fun rc => pb (bds_harmonic_add w (bo_inside w) rc cr cc))
  obtain ⟨a,ha,ap,xa⟩ := bv_reduce w hp (count_one w)
    (fun hit => bp_odd_one w hp (bhc_signed hit)) hx am_one_left
  obtain ⟨y,cy,_⟩ := (an_group w).inverse c
  have other : BUError Q e o A B x y v := by
    obtain ⟨g,j,q,l,s,cube,Ax,gj,qB,sq,sv⟩ := err
    exact ⟨g,j,q,l,s,cube,Ax,gj,qB,bs_neg_sq w sq cy,sv⟩
  have np : BVNull Q e o p p := ⟨e,e,p,count_one w,
    fun hit => bp_odd_one w hp (bhc_signed hit),.inl (count_one w),
    am_one_left,am_one_right w (cd_axis w hp.1)⟩
  obtain ⟨g,pg⟩ := (an_group w).reversible.onto p o
  have op : BVAt Q e o p o p :=
    ⟨g,pg,bv_null_diff w hp np (bv_blank w (bv_equal w hp am_refl)) pg⟩
  have yc : BVAt Q e o p c c := bv_equal w hp am_refl
  have yr := bv_diff w hp yc op cy cr
  obtain ⟨s,_,pp⟩ := cd_mul w hp.1 hp.1
  have grid := (bq_grid w hp.1 hp.2.1 pp).2
  obtain ⟨j,_,_,_,atC,_⟩ := grid a c ha hc ap cp
  obtain ⟨k,_,_,_,atR,_⟩ := grid a r ha hr ap rp
  have left : BUHit Q e o A B p j := bor_hit w hA hB hp err null ⟨a,c,atC,ap,cp,xa,yc⟩
  have right : BUHit Q e o A B p k := bor_hit w hA hB hp other null ⟨a,r,atR,ap,rp,xa,yr⟩
  have missC : ¬ BVMarked Q e o p F j := by
    rintro ⟨u,z,uz,_,_,cell,_,_,_,atZ⟩
    exact (away u z uz).1 (bv_at_move w atZ am_refl (bq_cell_unique w hp.1 cell atC am_refl).2)
  have missR : ¬ BVMarked Q e o p F k := by
    rintro ⟨u,z,uz,_,_,cell,_,_,_,atZ⟩
    have eq := (bq_cell_unique w hp.1 cell atR am_refl).2
    obtain ⟨d,zd,_⟩ := (an_group w).inverse z
    exact (away u z uz).2 d zd (bv_diff w hp (bv_at_move w atZ am_refl eq) op zd (an_swap w cr))
  obtain ⟨n,nj,div⟩ := atC
  obtain ⟨m,mk,alt⟩ := atR
  exact ⟨a,n,bpt_pair w cr lt (bor_loss w data unit hp col nj div cp ⟨left,missC⟩)
    (bor_loss w data unit hp col mk alt rp ⟨right,missR⟩)⟩

#print axioms bpt_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
