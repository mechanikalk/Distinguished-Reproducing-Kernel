import BCnVRise

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j n t u v x y z : X}

/-- Before the first hit both spaced readings vanish and the doubled
    triangle n(n+1) already fits one copy of c n. -/
theorem bcn_v_short (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (hn : rc_count Q e o n) (lt : Smaller Q e o n d)
    (read : BCnV Q e o d c n v) (tri : BCnT Q e o n t)
    (av : am_mul Q e o a v x) (tt : IntrinsicSum Q t t y)
    (cn : am_mul Q e o c n z) (zz : IntrinsicSum Q z z h) :
    BCnGap Q e o x y h := by
  obtain ⟨j,U,V,nj,first,second,Vv⟩ := read
  have Uo := bsp_past w hd nd hn lt first
  have hb := rc_succ hd db
  have hc := rc_succ hb bc
  obtain ⟨k,hk,_,nk⟩ := lt
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  have jl := az_rotate w (bp_swap w nk db nj) kl bc
  have hl := rc_succ hk kl
  have Vo := bsp_past w hc (roc_live w hb bc) (rc_succ hn nj)
    ⟨l,hl,roc_live w hk kl,jl⟩ second
  have vo := am_trans ((rc_add_zero w Vo).mp (an_swap w Vv)) Uo
  have xo := (am_zero w av).mpr (.inr vo)
  obtain ⟨r,hr,nn⟩ := cd_mul w hn hn
  obtain ⟨s,_,prod⟩ := cd_mul w hn (rc_succ hn nj)
  have ry := ba_triangle_double w nn tri tt
  have sy := (an_group w).single (ag_distrib w nj nn (am_one_right w (cd_axis w hn)) prod) ry
  have yz := be_mono w hn ⟨l,hl,jl⟩ (am_move w prod am_refl am_refl sy)
    (aq_comm w cn (cd_axis w hn))
  obtain ⟨q,yq⟩ := (an_group w).reversible.onto y o
  exact ⟨q,(ag_rows w am_refl am_refl (am_rev xo)).mp yq,y,count_add w hr hn ry,
    within_trans w yz ⟨z,count_mul w hc hn cn,zz⟩,.inr yq⟩

/-- At spacing d, compare the difference of the two spaced triangles
    with the unspaced triangle. Each full shift costs at most 2 d c. -/
theorem bcn_v (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (hn : rc_count Q e o n) (read : BCnV Q e o d c n v) (tri : BCnT Q e o n t)
    (dc : am_mul Q e o d c a) (av : am_mul Q e o a v x)
    (tt : IntrinsicSum Q t t y) (cn : am_mul Q e o c n z)
    (zz : IntrinsicSum Q z z h) : BCnGap Q e o x y h := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hc := rc_succ (rc_succ hd db) bc
  have nc := roc_live w (rc_succ hd db) bc
  have ha := count_mul w hd hc dc
  refine row_count_descent w (fun n => ∀ v t x y z h,
    BCnV Q e o d c n v → BCnT Q e o n t → am_mul Q e o a v x →
    IntrinsicSum Q t t y → am_mul Q e o c n z → IntrinsicSum Q z z h →
    BCnGap Q e o x y h) ?_ hn v t x y z h read tri av tt cn zz
  intro n hn ih v t x y z h read tri av tt cn zz
  have step : ∀ i, rc_count Q e o i → IntrinsicSum Q i d n → BCnGap Q e o x y h := by
    intro i hi id'
    obtain ⟨j,ij⟩ := plus i e
    obtain ⟨A,atI⟩ := (bk_at_data w (ba_ones w) hi).1 d hd nd
    obtain ⟨B,atJ⟩ := (bk_at_data w (ba_ones w) (rc_succ hi ij)).1 c hc nc
    obtain ⟨U,Bu⟩ := (an_group w).reversible.onto B A
    have prev : BCnV Q e o d c i U := ⟨j,A,B,ij,atI,atJ,Bu⟩
    obtain ⟨T,old⟩ := bo_exists w (bo_sum_data w (ba_ones w)) (rc_null am_refl) hi
    obtain ⟨R,aU,_⟩ := am_total w (cd_axis w ha) U
    obtain ⟨S,TT⟩ := plus T T
    obtain ⟨Z,_,ci⟩ := cd_mul w hc hi
    obtain ⟨H,ZZ⟩ := plus Z Z
    have base := ih i hi ⟨d,hd,nd,id'⟩ U T R S Z H prev old aU TT ci ZZ
    obtain ⟨j',l,m,p,q,r,s,k,ij',nl,lm,divP,divQ,pq,Uk⟩ :=
      bcn_v_rise w hd nd db bc hi id' prev read
    obtain ⟨P',_,ap⟩ := cd_mul w ha divP.1
    obtain ⟨Q',_,aq⟩ := cd_mul w ha divQ.1
    obtain ⟨D,_,di⟩ := cd_mul w hd hi
    obtain ⟨E,_,dl⟩ := cd_mul w hd (rc_succ hn nl)
    obtain ⟨L,ak,_⟩ := am_total w (cd_axis w ha) k
    obtain ⟨K,DE⟩ := plus D E
    obtain ⟨F,aa⟩ := plus a a
    have rise := bcn_gap_add w (bcn_v_quotient w hd bc ij' divP dc ap di)
      (bcn_v_quotient w hd bc lm divQ dc aq dl) (ag_distrib w pq ap aq ak) DE aa
    have Za := ag_distrib w id' ci (aq_comm w dc (cd_axis w hc)) cn
    exact bcn_gap_add w base rise (ag_distrib w Uk aU ak av)
      (bcn_v_triangle w hd hi id' nl old tri TT tt di dl DE) (bp_grid w Za Za zz ZZ aa)
  obtain ⟨i,hi,di|ni⟩ := rc_distance w hd hn
  · exact step i hi (an_swap w di)
  rcases hs_row_cases w i o with io|live
  · exact step o (rc_null am_refl) (an_swap w ((rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w io).mp ni))))
  exact bcn_v_short w hd nd db bc hn ⟨i,hi,live,ni⟩ read tri av tt cn zz

#print axioms bcn_v_short
#print axioms bcn_v
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
