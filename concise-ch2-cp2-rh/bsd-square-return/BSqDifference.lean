import BSqBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P W : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The same cleared error as in the endpoint check, with a bound
    that can also be used for differences of the two readings. -/
def BSqError (Q : X → X → Prop) (e o m v u x t z : X) : Prop :=
  ∀ a c r s, am_mul Q e o u x a → am_mul Q e o v t c →
    IntrinsicSum Q a c r → am_mul Q e o m r s → Box Q e o s z

theorem bsq_bend (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hv : rc_count Q e o v) (hu : rc_count Q e o u)
    (left : BSqError Q e o m v u x a z) (right : BSqError Q e o m v u y b z)
    (xi : IntrinsicSum Q x i y) (aj : IntrinsicSum Q a j b) (zz : IntrinsicSum Q z z t) :
    BSqError Q e o m v u i j t := by
  intro d c r s ui vj dc ms
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,ux,_⟩ := am_total w (cd_axis w hu) x
  obtain ⟨q,va,_⟩ := am_total w (cd_axis w hv) a
  obtain ⟨l,pq⟩ := plus p q
  obtain ⟨h,ml,_⟩ := am_total w (cd_axis w hm) l
  obtain ⟨P',uy,_⟩ := am_total w (cd_axis w hu) y
  obtain ⟨Q',vb,_⟩ := am_total w (cd_axis w hv) b
  obtain ⟨L,PQ⟩ := plus P' Q'
  obtain ⟨H,mL,_⟩ := am_total w (cd_axis w hm) L
  have lr := bp_grid w (ag_distrib w xi ux ui uy) (ag_distrib w aj va vj vb) PQ pq dc
  exact bq_box_diff w (right P' Q' L H uy vb PQ mL) (left p q l h ux va pq ml)
    (an_swap w (ag_distrib w lr ml ms mL)) zz

/-- Use the same upper square at each of the three endpoints. -/
theorem bsq_extent (w : rw_marked Q e o f M D P)
    (data : BOData Q e o W) (ha : rc_count Q e o a) (hn : rc_count Q e o n)
    (an : Within Q e o a n) (nn : am_mul Q e o n n z)
    (check : BSqCheck Q e o m v u a W) :
    ∃ x t, BOTotal Q e o W a x ∧ BOTotal Q e o (BAOnes Q e) a t ∧
      BSqError Q e o m v u x t z := by
  obtain ⟨x,ax⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) ha
  obtain ⟨t,at'⟩ := bo_exists w (bo_sum_data w (ba_ones w)) (rc_null am_refl) ha
  obtain ⟨q,_,aa⟩ := cd_mul w ha ha
  have tz := within_trans w (bcn_tri w ha at' aa).2 (be_both w ha hn an aa nn)
  exact ⟨x,t,ax,at',fun d c r s ux vt dc ms =>
    be_extent w tz (check x t d c r s ax at' ux vt dc ms)⟩

/-- Three consecutive successful checks bound the second difference
    8 (u W(n) + v) by four copies of the last square. -/
theorem bsq_twice (w : rw_marked Q e o f M D P)
    (data : BOData Q e o W) (eight : BGbEight Q e m)
    (hv : rc_count Q e o v) (hu : rc_count Q e o u)
    (ha : rc_count Q e o a) (ae : IntrinsicSum Q a e b) (be : IntrinsicSum Q b e n)
    (nn : am_mul Q e o n n z) (hW : ∀ x, W n x → rc_count Q e o x)
    (first : BSqCheck Q e o m v u a W) (middle : BSqCheck Q e o m v u b W)
    (last : BSqCheck Q e o m v u n W) (vv : IntrinsicSum Q v v y) :
    Within Q e o y z := by
  have hb := rc_succ ha ae
  have hn := rc_succ hb be
  have bn : Within Q e o b n := ⟨e,count_one w,be⟩
  have an := within_trans w ⟨e,count_one w,ae⟩ bn
  obtain ⟨l,L,al,aL,left⟩ := bsq_extent w data ha hn an nn first
  obtain ⟨r,R,br,bR,mid⟩ := bsq_extent w data hb hn bn nn middle
  obtain ⟨s,S,ns,nS,right⟩ := bsq_extent w data hn hn (bo_inside w) nn last
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,zz⟩ := plus z z
  obtain ⟨q,tt⟩ := plus t t
  have hm := (bgb_size w eight).1
  have ones := ba_ones w
  obtain ⟨g,bg⟩ := bo_exists w data (rc_null am_refl) hb
  obtain ⟨h,nh⟩ := bo_exists w data (rc_null am_refl) hn
  obtain ⟨G,bG⟩ := bo_exists w ones (rc_null am_refl) hb
  obtain ⟨H,nH⟩ := bo_exists w ones (rc_null am_refl) hn
  have low := bsq_bend w hm hv hu left mid
    (bk_next w (bo_sum_data w data) ha ae al bg br)
    (bk_next w (bo_sum_data w ones) ha ae aL bG bR) zz
  have high := bsq_bend w hm hv hu mid right
    (bk_next w (bo_sum_data w data) hb be br nh ns)
    (bk_next w (bo_sum_data w ones) hb be bR nH nS) zz
  obtain ⟨x,nx⟩ := data.1 n hn (roc_live w hb be)
  have jump := bsq_bend w hm hv hu low high (bk_next w data hb be bg nx nh)
    (bk_next w ones hb be bG (show BAOnes Q e n e from am_refl) nH) tt
  obtain ⟨c,hc,ux⟩ := cd_mul w hu (hW x nx)
  obtain ⟨j,cv⟩ := plus c v
  have hj := count_add w hc hv cv
  obtain ⟨k,_,mj⟩ := cd_mul w hm hj
  have kq := bk_upper w (jump c v j k ux (am_one_right w (cd_axis w hv)) cv mj)
  obtain ⟨d,p,two,four,more⟩ := eight
  have hd := rc_succ (count_one w) two
  have hp := count_add w hd hd four
  have dd := (ri_double w two).mpr four
  have np := aq_live w dd (ri_two_live w two) (ri_two_live w two)
  have pz := am_compose w dd ((ri_double w two).mpr zz) ((ri_double w two).mpr tt)
  obtain ⟨i,hi,dj⟩ := cd_mul w hd hj
  have pi := bhc_assoc w (aq_comm w ((ri_double w two).mpr more) (cd_axis w hp)) dj mj
  have yi := be_mono w hd ⟨c,hc,an_swap w cv⟩ ((ri_double w two).mpr vv) dj
  exact within_trans w yi (be_order w hp np hi (count_mul w hn hn nn) pi pz kq)

#print axioms BSqError
#print axioms bsq_bend
#print axioms bsq_extent
#print axioms bsq_twice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
