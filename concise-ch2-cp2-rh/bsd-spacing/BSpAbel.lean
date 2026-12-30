import BSpMix
import BSpSlope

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Before the last spacing, retain the next scaled weight and its
    product with the current signed prefix. They vanish together at n. -/
theorem bsp_accumulate (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (first : BKAt Q e o (BAOnes Q e) n e t)
    (scan : BOScan Q e o (BLAt Q e o (BAOnes Q e) F n) o i v)
    (stop : Within Q e o i n) (step : IntrinsicSum Q i e b)
    (next : BKAt Q e o (BAOnes Q e) n b y) (by' : am_mul Q e o b y u)
    (lv : am_mul Q e o l v z) :
    ∃ a c s r, BSpMix Q e o F n l i a c ∧ BOScan Q e o (BSpSlice Q e o F l) o i s ∧
      Whole Q e o s ∧ IntrinsicSum Q a u t ∧ am_mul Q e o u s r ∧ IntrinsicSum Q c r z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine scan (fun i v => ∀ b y u z, Within Q e o i n → IntrinsicSum Q i e b →
    BKAt Q e o (BAOnes Q e) n b y → am_mul Q e o b y u → am_mul Q e o l v z →
    ∃ a c s r, BSpMix Q e o F n l i a c ∧ BOScan Q e o (BSpSlice Q e o F l) o i s ∧
      Whole Q e o s ∧ IntrinsicSum Q a u t ∧ am_mul Q e o u s r ∧ IntrinsicSum Q c r z)
    ?_ ?_ b y u z stop step next by' lv
  · intro i v io vo b y u z _ ie next by' lv
    have eb := (rc_add_zero w io).mp (an_swap w ie)
    have ty := (bk_at_data w (ba_ones w) hn).2.2 e b t y (count_one w) (am_one_live w)
      eb first next
    have tu := am_congr w am_one_left by' eb ty
    have ht := (bk_at_data w (ba_ones w) hn).2.1 e t (count_one w) (am_one_live w) first
    exact ⟨o,o,o,o,fun _ start _ => start i o o io am_refl am_refl,
      bo_start io am_refl,.inl (rc_null am_refl),an_swap w ((rc_add_zero w am_refl).mpr
      (am_rev tu)),am_zero_right w (am_along (am_star_axis w (whole_real w ht)) tu),
      (rc_add_zero w am_refl).mpr (am_rev ((am_zero w lv).mpr (.inr vo)))⟩
  intro i d v V hi ih id' term b y u z dn de next by' lv
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨_,m,⟨x,T,dx,old,xt⟩,vm⟩ := term.resolve_right (fun miss => miss.1 (cd_zero w hd am_refl))
  have hx := data.2.1 d x hd nd dx
  obtain ⟨_,_,nn⟩ := cd_mul w hn hn
  obtain ⟨hT,W,dt,_⟩ := ba_triangle w hd nd hn nn old
  obtain ⟨L,lV,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨a,c,s,r,mix,pref,hs,aw,ws,cr⟩ := ih d T W L
    (within_trans w ⟨e,count_one w,id'⟩ dn) id' old dt lV
  obtain ⟨q,hq,dq⟩ := cover d hd nd dn
  obtain ⟨p,qx,_⟩ := am_total w (cd_axis w hq) x
  obtain ⟨S,sp⟩ := plus s p
  have hS := whole_add w hs (whole_mul w (.inl hq) hx qx) sp
  have read : BOScan Q e o (BSpSlice Q e o F l) o d S :=
    bo_next hi pref id' (.inl ⟨cd_zero w hd am_refl,p,⟨q,x,hq,dq,dx,qx⟩,sp⟩)
  obtain ⟨g,hg,gn,ug⟩ := bsp_slope w hd nd de hn old next dt by'
  obtain ⟨A,ag⟩ := plus a g
  obtain ⟨b₁,gs,_⟩ := am_total w (cd_axis w hg) S
  obtain ⟨C,cb⟩ := plus c b₁
  have gap : BSpGap Q e o n d g := ⟨b,T,y,W,u,de,old,next,dt,by',ug⟩
  have hy := (bk_at_data w (ba_ones w) hn).2.1 b y (rc_succ hd de) (roc_live w hd de) next
  obtain ⟨w₁,us,_⟩ := am_total w (am_closed w by' (am_star_axis w (whole_real w hy))) S
  refine ⟨A,C,S,w₁,fun P start add => add i d a c S g b₁ A C hi (mix P start add)
    id' dn read hS gap hg gn gs ag cb,read,hS,defect_assoc w ag (an_swap w ug) aw,us,?_⟩
  obtain ⟨k,lm,_⟩ := am_total w (cd_axis w hl) m
  obtain ⟨U,wS,_⟩ := am_total w (cd_axis w (count_mul w hd hT dt)) S
  have wp := bsp_scale w hd hq hx hT dq qx dt xt lm
  have rk := ag_distrib w sp ws wp wS
  exact defect_assoc w cb (ad_right w grp (an_swap w ug) gs us wS)
    (az_rotate w cr rk (ag_distrib w vm lV lm lv))

theorem bsp_abel (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (first : BKAt Q e o (BAOnes Q e) n e t)
    (total : BOTotal Q e o (BODiv Q e o F) n v) (lv : am_mul Q e o l v z) :
    BSpMix Q e o F n l n t z := by
  obtain ⟨b,nb⟩ := (an_group w).reversible.toProbeSum.total n e
  have hb := rc_succ hn nb
  have nz := roc_live w hn nb
  obtain ⟨y,atB⟩ := (bk_at_data w (ba_ones w) hn).1 b hb nz
  have yo := bsp_past w hb nz hn ⟨e,count_one w,am_one_live w,nb⟩ atB
  have by' := am_move w (am_zero_right w (cd_axis w hb)) am_refl (am_rev yo) am_refl
  obtain ⟨a,c,s,r,mix,_,_,ao,os,cr⟩ := bsp_accumulate w data hn hl cover first
    (ba_fold w data hn total) (bo_inside w) nb atB by' lv
  exact bsp_mix_move w mix ((rc_add_zero w am_refl).mp ao)
    ((rc_add_zero w ((am_zero w os).mpr (.inl am_refl))).mp cr)

#print axioms bsp_accumulate
#print axioms bsp_abel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
