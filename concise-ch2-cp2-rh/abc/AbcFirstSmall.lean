import AbcFirstSmallScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d j k t L : X}

/-- Keep the same decomposition when raising its index. -/
theorem abc_first_small_promote (w : rw_marked Q e o f M D P)
    (kj : Within Q e o k j) (hit : AbcFirstPoint Q e o d k a b c) :
    AbcFirstPoint Q e o d j a b c := by
  obtain ⟨even,n,r,point,miss⟩ := hit
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  exact ⟨even,n,r,point,fun bound => miss
    (abc_fold_lower w hc nc hr nr (count_one w) (am_one_live w) kj bound)⟩

/-- The number of outer steps depends only on t. Choose the index
    first, then raise every starting comparison b ≤ L a to t B ≤ L A. -/
theorem abc_first_small_iterate (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hL : rc_count Q e o L)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o k j ∧
      ∀ a b c y, AbcFirstPoint Q e o d k a b c → am_mul Q e o L a y → Within Q e o b y →
        ∃ A B C u v, Within Q e o c C ∧ AbcFirstPoint Q e o d j A B C ∧
          am_mul Q e o t B u ∧ am_mul Q e o L A v ∧ Within Q e o u v := by
  refine rc_induct ht (fun i => (¬ SameRow Q i o) →
    ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o k j ∧
      ∀ a b c y, AbcFirstPoint Q e o d k a b c → am_mul Q e o L a y → Within Q e o b y →
        ∃ A B C u v, Within Q e o c C ∧ AbcFirstPoint Q e o d j A B C ∧
          am_mul Q e o i B u ∧ am_mul Q e o L A v ∧ Within Q e o u v) ?_ ?_ nt
  · exact fun _ io ni => (ni io).elim
  intro i m hi prev im _
  rcases hs_row_cases w i o with io|ni
  · have em := (rc_add_zero w io).mp (an_swap w im)
    refine ⟨k,hk,nk,abc_within_self w k,?_⟩
    intro a b c y hit La low
    exact ⟨a,b,c,b,y,abc_within_self w c,hit,am_move w am_one_left em am_refl am_refl,La,low⟩
  obtain ⟨j,hj,nj,kj,old⟩ := prev ni
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,jl⟩ := plus j e
  obtain ⟨J,lj⟩ := plus l j
  have hl := rc_succ hj jl
  have jJ : Within Q e o j J := ⟨l,hl,an_swap w lj⟩
  refine ⟨J,count_add w hl hj lj,abc_add_live w hj hl nj (an_swap w lj),within_trans w kj jJ,?_⟩
  intro a b c y hit La low
  obtain ⟨A,B,C,x,z,cC,mid,iB,LA,xz⟩ := old a b c y hit La low
  obtain ⟨U,V,Z,u,r,s,add,uu,_,_,AC,dr,ds,BB,out⟩ :=
    (abc_first_branch w two jl lj mid).2
  obtain ⟨_,_,_,point,_⟩ := mid
  have hC := (abc_positive w point).1
  have hu := count_add w point.1 hC add
  have Cu : Within Q e o C u := ⟨A,point.1,an_swap w add⟩
  have CZ := within_trans w Cu (count_square_bound w hu uu)
  obtain ⟨p,q,mV,LU,pq⟩ := abc_first_small_step w two hL hi ni im
    point.1 point.2.1 point.2.2.2.2.2.1 iB LA xz AC dr ds BB
  exact ⟨U,V,Z,p,q,within_trans w cC CZ,out,mV,LU,pq⟩

/-- One index works for every selected height. If the first summand
    already satisfies the bound, keep it. Otherwise 4L² controls the
    outer steps and one inner step produces the required summand. -/
theorem abc_first_small (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hL : rc_count Q e o L) (nL : ¬ SameRow Q L o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ j, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ ∀ c, AbcEarlyHeight Q e o k c →
      ∃ a b C R, Within Q e o c C ∧ AbcFirstPoint Q e o d j a b C ∧
        am_mul Q e o L a R ∧ Within Q e o R C := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨p,lk⟩ := plus l k
  have hl := rc_succ hk kl
  have hp := count_add w hl hk lk
  have np := abc_add_live w hk hl nk (an_swap w lk)
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨F,hF,dd⟩ := cd_mul w hd hd
  obtain ⟨H,hH,LF⟩ := cd_mul w hL hF
  obtain ⟨t,ht,LH⟩ := cd_mul w hL hH
  have nt := aq_live w LH nL (aq_live w LF nL (aq_live w dd nd nd))
  obtain ⟨i,hi,ni,pi,run⟩ := abc_first_small_iterate w two hL hp np ht nt
  obtain ⟨m,im⟩ := plus i e
  obtain ⟨j,mi⟩ := plus m i
  have hm := rc_succ hi im
  have ij : Within Q e o i j := ⟨m,hm,an_swap w mi⟩
  refine ⟨j,count_add w hm hi mi,abc_add_live w hi hm ni (an_swap w mi),?_⟩
  intro c pick
  obtain ⟨a,b,z,cz,start⟩ := abc_first_start w two kl lk pick
  have copy := start
  obtain ⟨_,_,_,base,_⟩ := copy
  have hz := (abc_positive w base).1
  obtain ⟨y,hy,La⟩ := cd_mul w hL base.1
  rcases abc_order w hy hz with yz|⟨g,hg,_,zg⟩
  · exact ⟨a,b,z,y,cz,abc_first_small_promote w (within_trans w pi ij) start,La,yz⟩
  have bz : Within Q e o b z := ⟨a,base.1,an_swap w base.2.2.2.2.2.1⟩
  obtain ⟨A,B,C,x,v,zC,mid,tB,LA,xv⟩ := run a b z y start La (within_trans w bz ⟨g,hg,zg⟩)
  obtain ⟨U,V,Z,r,s,CC,AB,dr,ds,out⟩ := (abc_first_branch w two im mi mid).1
  obtain ⟨_,_,_,point,_⟩ := mid
  have CZ := count_square_bound w (abc_positive w point).1 CC
  have hU := count_mul w hd (count_mul w hd (count_mul w point.1 point.2.1 AB) dr) ds
  obtain ⟨R,_,LU⟩ := cd_mul w hL hU
  exact ⟨U,V,Z,R,within_trans w cz (within_trans w zC CZ),out,LU,
    abc_first_small_finish w hL nL dd hH LF LH point.1 point.2.1 point.2.2.2.2.2.1
      tB LA xv AB dr ds CC LU⟩

#print axioms abc_first_small_promote
#print axioms abc_first_small_iterate
#print axioms abc_first_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
