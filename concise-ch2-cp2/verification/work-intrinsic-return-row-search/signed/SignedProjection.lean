import SignedIncidence
import RowAreaBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

variable {a' b' c' d' k' u' v' : X}

theorem hs_args (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) : Aligned Q e a ∧ Aligned Q e b := by
  obtain ⟨_,_,_,_,bi,ai,_⟩ := h
  exact ⟨ad_axis w ai,am_star_axis w bi⟩

theorem hs_swap (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (st : am_star Q e o r s) :
    hs_pair Q e o sign b y a x s := by
  obtain ⟨ra,rb⟩ := hs_args w h
  obtain ⟨_,rev⟩ := hs_total w sign rb ra y x
  have eq := am_star_congr w (hs_adjoint w h rev) st am_refl
  obtain ⟨i,u,v,t,ai,bi,yx,vt,sum⟩ := rev
  exact ⟨i,u,v,t,ai,bi,yx,vt,(ag_rows w am_refl am_refl eq).mp sum⟩

theorem hs_reverse_sign (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) : hs_sign Q o sign b a := by
  cases sign with
  | true => exact am_rev h
  | false => exact an_swap w h

theorem hs_add (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x c z r) (g : hs_pair Q e o sign b y c z s)
    (ab : IntrinsicSum Q a b d) (xy : IntrinsicSum Q x y v) (rs : IntrinsicSum Q r s t) :
    hs_pair Q e o sign d v c z t := by
  obtain ⟨i,p,u,m,ci,ai,xz,um,pm⟩ := h
  obtain ⟨j,q,l,n,cj,bj,yz,ln,qn⟩ := g
  have bi := am_move w bj am_refl (am_star_congr w cj ci am_refl) am_refl
  have rd := an_sum_axis w (ad_axis w ai) (ad_axis w bi) ab
  obtain ⟨k,di,_⟩ := am_total w rd i
  obtain ⟨h',ul⟩ := (an_group w).reversible.toProbeSum.total u l
  obtain ⟨z',mn,rev⟩ := hp_sign_sum w um ln ul
  exact ⟨i,k,h',z',ci,di,ap_add w xz yz xy ul,hs_reverse_sign w rev,
    raq_medial w pm qn (ad_right w (an_group w) ab ai bi di) mn rs⟩

/-- The removed component (c,u) is k times the pole (b,y).
    The remaining component (d,v) is incident with the pole. -/
def hs_drop (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y k c u d v : X) :=
  am_mul Q e o k b c ∧ am_mul Q e o k y u ∧
  IntrinsicSum Q c d a ∧ IntrinsicSum Q u v x ∧ hs_pair Q e o sign d v b y o

theorem hs_drop_value (w : rw_marked Q e o f M D P)
    (xy : hs_pair Q e o sign a x b y r) (yy : hs_pair Q e o sign b y b y j)
    (nj : ¬ SameRow Q j o) (h : hs_drop Q e o sign a x b y k c u d v) :
    hs_div Q e o r j k := by
  obtain ⟨kb,ky,cd,uv,vy⟩ := h
  obtain ⟨p,kp,_⟩ := am_total w (ad_axis w kb) j
  have po := ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).2
  have pr := hs_unique w (hs_add w (hs_first w yy kb ky kp) vy cd uv po) xy
  exact (hs_div_exact w (hs_axis w yy) nj).mpr (am_move w kp am_refl am_refl pr)

/-- Only the pole must be nonnull for the decomposition. -/
theorem hs_drop_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (x : X) (yy : hs_pair Q e o sign b y b y j)
    (nj : ¬ SameRow Q j o) :
    ∃ k c u d v, hs_drop Q e o sign a x b y k c u d v := by
  have g := an_group w
  have rb := (hs_args w yy).1
  obtain ⟨r,xy⟩ := hs_total w sign ra rb x y
  obtain ⟨k,kj⟩ := ap_divide w (hs_axis w yy) (hs_axis w xy) nj
  obtain ⟨c,kb,_⟩ := am_total w (ad_axis w kj) b
  obtain ⟨u,ky,_⟩ := am_total w (ad_axis w kj) y
  obtain ⟨d,cd⟩ := g.reversible.onto c a
  obtain ⟨v,uv⟩ := g.reversible.onto u x
  have rd := az_diff_axis w (am_closed w kb rb) ra cd
  obtain ⟨l,vy⟩ := hs_total w sign rd rb v y
  obtain ⟨n,rl⟩ := g.reversible.toProbeSum.total r l
  have nr := hs_unique w (hs_add w (hs_first w yy kb ky kj) vy cd uv rl) xy
  have lo := g.cancel rl (g.reversible.toProbeSum.zero g.origin r).2 nr
  exact ⟨k,c,u,d,v,kb,ky,cd,uv,(hs_zero w vy).mp lo⟩

theorem hs_drop_unique (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (yy : hs_pair Q e o sign b y b y j) (nj : ¬ SameRow Q j o)
    (h : hs_drop Q e o sign a x b y k c u d v)
    (g : hs_drop Q e o sign a x b y k' c' u' d' v') :
    SameRow Q k k' ∧ SameRow Q c c' ∧ SameRow Q u u' ∧ SameRow Q d d' ∧ SameRow Q v v' := by
  obtain ⟨_,xy⟩ := hs_total w sign ra (hs_args w yy).1 x y
  have kk := hs_div_unique w (hs_drop_value w xy yy nj h) (hs_drop_value w xy yy nj g)
    am_refl am_refl
  obtain ⟨kb,ky,cd,uv,_⟩ := h
  obtain ⟨kb',ky',cd',uv',_⟩ := g
  have cc := am_congr w kb kb' kk am_refl
  have uu := am_congr w ky ky' kk am_refl
  have group := an_group w
  exact ⟨kk,cc,uu,group.cancel ((ag_rows w cc am_refl am_refl).mp cd) cd' am_refl,
    group.cancel ((ag_rows w uu am_refl am_refl).mp uv) uv' am_refl⟩

/-- Orthogonal decomposition and the discarded norm need only a
    nonnull pole. The input vector itself may be null. -/
theorem hs_decompose (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign a x a x i) (yy : hs_pair Q e o sign b y b y j)
    (nj : ¬ SameRow Q j o) (xy : hs_pair Q e o sign a x b y m)
    (yx : hs_pair Q e o sign b y a x n) (mn : am_mul Q e o m n s)
    (drop : hs_drop Q e o sign a x b y k c u d v) :
    ∃ p l, hs_pair Q e o sign d v c u o ∧ hs_pair Q e o sign c u d v o ∧
      hs_pair Q e o sign c u c u p ∧ hs_pair Q e o sign d v d v l ∧
      hs_pair Q e o sign a x d v l ∧ hs_pair Q e o sign d v a x l ∧
      IntrinsicSum Q p l i ∧ am_mul Q e o j p s ∧ hs_div Q e o s j p := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have rj := hs_axis w yy
  have kj := (hs_div_exact w rj nj).mp (hs_drop_value w xy yy nj drop)
  obtain ⟨kb,ky,cd,uv,vy⟩ := drop
  have rk := ad_axis w ky
  obtain ⟨k',rk',kk',_⟩ := am_star_total w rk
  have vu := hs_second w vy kk' kb ky (am_zero_right w rk')
  have uv' := hs_swap w vu am_star_zero
  obtain ⟨rc,rd⟩ := hs_args w uv'
  obtain ⟨p,uu⟩ := hs_total w sign rc rc u u
  obtain ⟨l,vv⟩ := hs_total w sign rd rd v v
  have ux := hs_swap w (hs_add w uu vu cd uv (zero p).2) (hs_adjoint w uu uu)
  have vx := hs_swap w (hs_add w uv' vv cd uv (zero l).1) (hs_adjoint w vv vv)
  obtain ⟨z,pl⟩ := g.reversible.toProbeSum.total p l
  have total := (ag_rows w am_refl am_refl (hs_unique w (hs_add w ux vx cd uv pl) xx)).mp pl
  obtain ⟨_,kn,_⟩ := am_total w rk n
  have kp := am_move w kn am_refl am_refl (hs_unique w (hs_first w yx kb ky kn) ux)
  obtain ⟨_,jp,_⟩ := am_total w rj p
  have jp' := am_move w jp am_refl am_refl
    (am_congr w (am_compose w (aq_comm w kj rj) kp jp) mn am_refl am_refl)
  have xv := hs_add w uv' vv cd uv (zero l).1
  exact ⟨p,l,vu,uv',uu,vv,xv,vx,total,jp',
    (hs_div_exact w rj nj).mpr (aq_comm w jp' (hs_axis w uu))⟩

/-- Gram formula for the residual even when the original vector is
    null. The determinant is the unique difference r - s on rows. -/
theorem hs_residual_gram (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign a x a x i) (yy : hs_pair Q e o sign b y b y j)
    (nj : ¬ SameRow Q j o) (xy : hs_pair Q e o sign a x b y m)
    (yx : hs_pair Q e o sign b y a x n) (mn : am_mul Q e o m n s)
    (ij : am_mul Q e o i j r) (drop : hs_drop Q e o sign a x b y k c u d v) :
    hs_pair Q e o sign d v b y o ∧
    ∃ l z, hs_pair Q e o sign d v d v l ∧ hs_pair Q e o sign a x d v l ∧
      IntrinsicSum Q z s r ∧ hs_div Q e o z j l := by
  obtain ⟨_,l,_,_,_,vv,xv,_,sum,jp,_⟩ := hs_decompose w xx yy nj xy yx mn drop
  have rj := hs_axis w yy
  obtain ⟨z,jl,_⟩ := am_total w rj l
  have sz := ag_distrib w sum jp jl (aq_comm w ij rj)
  exact ⟨drop.2.2.2.2,l,z,vv,xv,an_swap w sz,
    (hs_div_exact w rj nj).mpr (aq_comm w jl (hs_axis w vv))⟩

/-- Comparing a vector with its nonnull projection exchanges the two
    normalized readings. -/
theorem hs_residual (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign a x a x i) (vv : hs_pair Q e o sign d v d v l)
    (xv : hs_pair Q e o sign a x d v l) (vx : hs_pair Q e o sign d v a x l)
    (ni : ¬ SameRow Q i o) (nl : ¬ SameRow Q l o)
    (qi : am_mul Q e o q i l) (qt : IntrinsicSum Q q t e) :
    hs_read Q e o sign a x d v t q := by
  have rl := hs_axis w vv
  obtain ⟨r,il,_⟩ := am_total w (hs_axis w xx) l
  obtain ⟨s,ll,_⟩ := am_total w rl l
  obtain ⟨z,qz,_⟩ := am_total w (ad_axis w qi) r
  have zs := am_rev (am_assoc w qi il ll qz)
  have nr := aq_live w il ni nl
  exact ⟨i,l,l,l,r,s,xx,vv,xv,vx,il,ll,nr,
    (hs_div_exact w (am_closed w il rl) nr).mpr (am_move w qz am_refl am_refl zs),an_swap w qt⟩

/-- Both normalized ratios equal the original norm readings of the
    removed and retained components. This works with either sign. -/
theorem hs_projection (w : rw_marked Q e o f M D P)
    (h : hs_read Q e o sign a x b y q t) (xx : hs_pair Q e o sign a x a x i) :
    ∃ k c u d v p l, hs_drop Q e o sign a x b y k c u d v ∧
      hs_pair Q e o sign d v c u o ∧ hs_pair Q e o sign c u d v o ∧
      hs_pair Q e o sign c u c u p ∧ hs_pair Q e o sign d v d v l ∧
      IntrinsicSum Q p l i ∧ hs_div Q e o p i t ∧ hs_div Q e o l i q ∧
      (¬ SameRow Q l o → hs_read Q e o sign a x d v t q) := by
  have g := an_group w
  obtain ⟨_,j,m,n,r,s,xx',yy,xy,yx,ij',mn,nr,div,qt⟩ := h
  have ij := am_move w ij' (hs_unique w xx' xx) am_refl am_refl
  have ri := hs_axis w xx
  have rj := hs_axis w yy
  have ni : ¬ SameRow Q i o := fun z => nr ((am_zero w ij).mpr (.inl z))
  have nj : ¬ SameRow Q j o := fun z => nr ((am_zero w ij).mpr (.inr z))
  have tr := (hs_div_exact w (am_closed w ij rj) nr).mp div
  have ra := (hs_args w xx).1
  obtain ⟨k,c,u,d,v,drop⟩ := hs_drop_total w ra x yy nj
  obtain ⟨p,l,vu,uv',uu,vv,xv,vx,total,jp',_⟩ := hs_decompose w xx yy nj xy yx mn drop
  obtain ⟨_,ti,_⟩ := am_total w (ad_axis w tr) i
  have jt := aq_comm w (am_compose w ti ij tr) rj
  have tp := am_move w ti am_refl am_refl ((am_cancel w nj jt jp').mpr am_refl)
  obtain ⟨_,qi,_⟩ := am_total w (az_diff_axis w (ad_axis w tr) am_unit (an_swap w qt)) i
  have both := ad_right w g (an_swap w qt) tp qi am_one_left
  have ql := am_move w qi am_refl am_refl (g.cancel both total am_refl)
  exact ⟨k,c,u,d,v,p,l,drop,vu,uv',uu,vv,total,
    (hs_div_exact w ri ni).mpr tp,(hs_div_exact w ri ni).mpr ql,
    fun nl => hs_residual w xx vv xv vx ni nl ql qt⟩

#print axioms hs_args
#print axioms hs_swap
#print axioms hs_reverse_sign
#print axioms hs_add
#print axioms hs_drop
#print axioms hs_drop_value
#print axioms hs_drop_total
#print axioms hs_drop_unique
#print axioms hs_decompose
#print axioms hs_residual_gram
#print axioms hs_residual
#print axioms hs_projection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
