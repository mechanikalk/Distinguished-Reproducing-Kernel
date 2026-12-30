import BPtLift
import BPtFixed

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

/-- Either sign already marked on this column would preclude one
    of the two deletions. This uses just one actual prime grid. -/
theorem bpt_both (w : rw_marked Q e o f M D P)
    (left : BOrLoss Q e o A B h F G c p a n)
    (right : BOrLoss Q e o A B h F G r p a m)
    (cr : IntrinsicSum Q c r p) (yz : IntrinsicSum Q y z o)
    (nt : IntrinsicSum Q n e t) (cell : BVCell Q e o p x y t) :
    BCuFresh Q F x y ∧ BCuFresh Q F x z := by
  obtain ⟨hp,_,_,div,_,i,_,_,_,_,_,_,_,ni,_,si,_⟩ := left
  obtain ⟨_,_,_,rem',rp,u,_,_,_,_,_,_,_,mu,_,su,_⟩ := right
  have ti := (an_group w).single nt ni
  have yc := bam_cell w hp cell nt div
  have np : BVNull Q e o p p := ⟨e,e,p,count_one w,
    fun hit => bp_odd_one w hp (bhc_signed hit),.inl (count_one w),
    am_one_left,am_one_right w (cd_axis w hp.1)⟩
  obtain ⟨g,pg⟩ := (an_group w).reversible.onto p o
  have op : BVAt Q e o p o p :=
    ⟨g,pg,bv_null_diff w hp np (bv_blank w (bv_equal w hp am_refl)) pg⟩
  have zr := bv_diff w hp yc op yz cr
  have second : BVCell Q e o p x z u := by
    obtain ⟨b,l,first,_,_,xb,_⟩ := cell
    have base : BQCell Q e o p t a c := ⟨n,nt,div⟩
    have ba := (bq_cell_unique w hp.1 first base am_refl).1
    exact ⟨a,r,⟨m,mu,rem'⟩,rem'.2.2.1,rp,bv_at_move w xb am_refl ba,zr⟩
  exact ⟨fun b v hit xb yv => si.2.2.2.2 ⟨b,v,hit,bv_cell_move w cell xb yv ti⟩,
    fun b v hit xb zv => su.2.2.2.2 ⟨b,v,hit,bv_cell_move w second xb zv am_refl⟩⟩

/-- The two excluded signs exhaust the possibilities for every
    earlier point on that same abscissa. -/
theorem bpt_fresh (w : rw_marked Q e o f M D P)
    (list : BVList Q e o A B i F) (pt : BUPoint Q e o A B x y)
    (yz : IntrinsicSum Q y z o) (mark : BPtMark Q e o A B h F G x y z c p a n d q) :
    BVFresh Q F x := by
  obtain ⟨⟨_,r,_,_,_,_,cr,_,_,_,_,left,right⟩,t,nt,pick⟩ := mark
  have signs : BCuFresh Q F x y ∧ BCuFresh Q F x z := by
    rcases pick with ⟨cell,_⟩|⟨cell,_⟩
    · have both := bpt_both w left right cr (an_swap w yz) nt cell
      exact ⟨both.2,both.1⟩
    exact bpt_both w left right cr yz nt cell
  have all : BCuList Q e o A B i F := by
    refine list (fun l H => BCuList Q e o A B l H) (fun _ so => bcu_empty so) ?_
    exact fun _ _ _ _ _ old st point fresh =>
      bcu_insert old st point (fun a b hit xa _ => fresh a b hit xa)
  intro u v hit xu
  obtain ⟨_,_,a₁,b₁,c₁,d₁,g,⟨l,xx,xl⟩,Ax,ab,cB,yy,go'⟩ := pt
  obtain ⟨_,_,k,r₁,s,b,h',⟨j,uu,uj⟩,Au,kl,sB,vv,ho'⟩ := bcu_points w all u v hit
  have grp := an_group w
  have ak := am_congr w xl uj xu (am_congr w xx uu xu xu)
  have br := am_congr w Ax Au am_refl xu
  have cs := grp.single ((ag_rows w ak br am_refl).mp ab) kl
  have db := grp.single ((ag_rows w cs am_refl am_refl).mp cB) sB
  have gh := grp.cancel (an_swap w go') (an_swap w ho') db
  rcases rr_square_split w (am_move w yy am_refl am_refl gh) vv with yv|yv
  · exact signs.1 u v hit xu yv
  exact signs.2 u v hit xu (grp.cancel yz yv am_refl)

/-- Recover the whole conjunction for this candidate, in both directions. -/
theorem bpt_same (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e j) (prime : CountPrime Q e o j)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F) :
    BPtSeen Q e o A B h j F G x y ↔
      BUPoint Q e o A B x y ∧ BPoAt Q e o j j x ∧ BVFresh Q F x := by
  constructor
  · intro seen
    obtain ⟨pt,pole⟩ := bpt_recover w two prime hA hB seen
    obtain ⟨_,_,z,_,yz,_,_,all⟩ := seen
    have ho : Whole Q e o o := .inl (rc_null am_refl)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mark,_⟩ :=
      bv_witness w (all o (zr_whole w ho) (bpo_whole w prime ho) o (rc_null am_refl))
    exact ⟨pt,pole,bpt_fresh w list pt yz mark⟩
  exact fun ⟨pt,pole,fresh⟩ => bpt_fixed w two prime hA hB mask nh path list pt fresh pole

#print axioms bpt_both
#print axioms bpt_fresh
#print axioms bpt_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
