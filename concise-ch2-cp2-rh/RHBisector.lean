import RHCompactColumn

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

variable {g h A B C D₀ E F G H I J N R S T U V W Y Z : X}

variable {sign : Bool}

/-- j is the diagonal at the focus and m the squared modulus of
    the mixed comparison. Neither reading requires a division. -/
def Focus (Q : X → X → Prop) (e o : X) (sign : Bool) (c z a x j m : X) :=
  hs_pair Q e o sign a x a x j ∧
    ∃ l r, hs_pair Q e o sign c z a x l ∧ hs_pair Q e o sign a x c z r ∧ am_mul Q e o l r m

/-- The signed bisector polynomial at (c,z). Its two terms use the
    opposite focus's diagonal. It is defined even at a null probe. -/
def BisectorValue (Q : X → X → Prop) (e o : X) (sign : Bool) (c z a x b y r : X) :=
  ∃ j m k n, Focus Q e o sign c z a x j m ∧ Focus Q e o sign c z b y k n ∧
    hp_minor Q e o m n j k r

theorem focus_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (rc : Aligned Q e c) (ra : Aligned Q e a) (z x : X) :
    ∃ j m, Focus Q e o sign c z a x j m := by
  obtain ⟨j,jj⟩ := hs_total w sign ra ra x x
  obtain ⟨l,lx⟩ := hs_total w sign rc ra z x
  obtain ⟨r,rx⟩ := hs_total w sign ra rc x z
  obtain ⟨m,lr,_⟩ := am_total w (hs_axis w lx) r
  exact ⟨j,m,jj,l,r,lx,rx,lr⟩

theorem focus_axis (w : rw_marked Q e o f M D P) (h : Focus Q e o sign c z a x j m) :
    Aligned Q e m := by
  obtain ⟨_,_,_,_,ax,prod⟩ := h
  exact am_closed w prod (hs_axis w ax)

theorem focus_unique (w : rw_marked Q e o f M D P)
    (left : Focus Q e o sign c z a x j m) (right : Focus Q e o sign c z a x k n) :
    SameRow Q j k ∧ SameRow Q m n := by
  obtain ⟨aa,_,_,cx,xc,lr⟩ := left
  obtain ⟨bb,_,_,cy,yc,st⟩ := right
  exact ⟨hs_unique w aa bb,am_congr w lr st (hs_unique w cx cy) (hs_unique w xc yc)⟩

theorem bisector_minor (w : rw_marked Q e o f M D P)
    (one : Focus Q e o sign c z a x j m) (two : Focus Q e o sign c z b y k n) :
    BisectorValue Q e o sign c z a x b y r ↔ hp_minor Q e o m n j k r := by
  refine ⟨?_,fun det => ⟨j,m,k,n,one,two,det⟩⟩
  rintro ⟨_,_,_,_,left,right,p,q,mk,nj,sum⟩
  obtain ⟨aj,am⟩ := focus_unique w left one
  obtain ⟨bk,bn⟩ := focus_unique w right two
  exact ⟨p,q,am_move w mk am bk am_refl,am_move w nj bn aj am_refl,sum⟩

theorem bisector_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (rc : Aligned Q e c) (ra : Aligned Q e a) (rb : Aligned Q e b) (z x y : X) :
    ∃ r, BisectorValue Q e o sign c z a x b y r ∧
      ∀ s, BisectorValue Q e o sign c z a x b y s → SameRow Q s r := by
  obtain ⟨j,m,left⟩ := focus_total w sign rc ra z x
  obtain ⟨k,n,right⟩ := focus_total w sign rc rb z y
  obtain ⟨r,det⟩ := hp_minor_total w (focus_axis w left) (focus_axis w right) j k
  exact ⟨r,(bisector_minor w left right).mpr det,
    fun _ h => hp_minor_unique w ((bisector_minor w left right).mp h) det⟩

/-- The incidence determinant is the denominator times the quadrance. -/
theorem incidence_minor (w : rw_marked Q e o f M D P)
    (read : hs_read Q e o sign a x b y q t) :
    (SameRow Q t o ↔ hs_pair Q e o sign a x b y o) ∧
    ∃ i j l r N s, hs_pair Q e o sign a x a x i ∧ hs_pair Q e o sign b y b y j ∧
      hs_pair Q e o sign a x b y l ∧ hs_pair Q e o sign b y a x r ∧
      am_mul Q e o i j N ∧ ¬ SameRow Q N o ∧ hp_minor Q e o i l r j s ∧ am_mul Q e o q N s := by
  have rq := am_star_axis w (hs_laws w read).2.1
  refine ⟨hs_incident w read,?_⟩
  obtain ⟨i,j,l,r,N,h,xx,yy,xy,yx,ij,lr,nz,div,qt⟩ := read
  obtain ⟨s,qs,_⟩ := am_total w rq N
  have tn := (hs_div_exact w (am_closed w ij (hs_axis w yy)) nz).mp div
  exact ⟨i,j,l,r,N,s,xx,yy,xy,yx,ij,nz,
    ⟨N,h,ij,lr,ad_right w (an_group w) (an_swap w qt) tn qs am_one_left⟩,qs⟩

/-- Wherever both normalized readings exist, clearing the three
    nonzero diagonals gives exactly the bisector polynomial. -/
theorem bisector_gap (w : rw_marked Q e o f M D P)
    (left : hs_read Q e o sign c z a x q t) (right : hs_read Q e o sign c z b y p s)
    (sg : IntrinsicSum Q s g t) :
    ∃ i j k u N, hs_pair Q e o sign c z c z i ∧ hs_pair Q e o sign a x a x j ∧
      hs_pair Q e o sign b y b y k ∧ am_mul Q e o i j u ∧ am_mul Q e o u k N ∧
      ¬ SameRow Q N o ∧ ∀ r, BisectorValue Q e o sign c z a x b y r ↔ am_mul Q e o g N r := by
  have rg := az_diff_axis w (am_star_axis w (hs_laws w right).2.2.1)
    (am_star_axis w (hs_laws w left).2.2.1) sg
  obtain ⟨i,j,l,r,u,m,xx,aa,xa,ax,ij,lr,nu,tm,_⟩ := left
  obtain ⟨_,k,h,d,v,n,xx',bb,xb,bx,ik',hd,nv,sn,_⟩ := right
  have ik := am_move w ik' (hs_unique w xx' xx) am_refl am_refl
  have rk := hs_axis w bb
  have rj := hs_axis w aa
  have tu := (hs_div_exact w (am_closed w ij rj) nu).mp tm
  have sv := (hs_div_exact w (am_closed w ik rk) nv).mp sn
  obtain ⟨N,uk,_⟩ := am_total w (am_closed w ij rj) k
  obtain ⟨_,vj',_⟩ := am_total w (am_closed w ik rk) j
  have vj := am_move w vj' am_refl am_refl (az_actions w (ap_star_add w)
    (aq_comm w ik rk) (aq_comm w vj' rj) (aq_comm w ij rj) (aq_comm w uk rk))
  have live := aq_live w uk nu (fun z => nv ((am_zero w ik).mpr (.inr z)))
  obtain ⟨L,tl,_⟩ := am_total w (ad_axis w tu) N
  obtain ⟨R,sr,_⟩ := am_total w (ad_axis w sv) N
  obtain ⟨Z,gz,_⟩ := am_total w rg N
  have det : hp_minor Q e o m n j k Z :=
    ⟨L,R,am_compose w tu uk tl,am_compose w sv vj sr,ad_right w (an_group w) sg sr gz tl⟩
  have one : Focus Q e o sign c z a x j m := ⟨aa,l,r,xa,ax,lr⟩
  have two : Focus Q e o sign c z b y k n := ⟨bb,h,d,xb,bx,hd⟩
  refine ⟨i,j,k,u,N,xx,aa,bb,ij,uk,live,fun z => (bisector_minor w one two).trans ?_⟩
  exact ⟨fun h => am_move w gz am_refl am_refl (hp_minor_unique w det h),fun h => by
    obtain ⟨_,_,mk,nj,sum⟩ := det
    exact ⟨_,_,mk,nj,(ag_rows w am_refl (am_congr w gz h am_refl am_refl) am_refl).mp sum⟩⟩

theorem bisector_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (left : hs_read Q e o sign c z a x q t) (right : hs_read Q e o sign c z b y p s) :
    BisectorValue Q e o sign c z a x b y o ↔ t = s := by
  obtain ⟨g,sg⟩ := (an_group w).reversible.onto s t
  obtain ⟨_,_,_,_,_,_,_,_,_,_,live,test⟩ := bisector_gap w left right sg
  refine (test o).trans ⟨fun prod => ?_,?_⟩
  · have zero := ((am_zero w prod).mp am_refl).resolve_right live
    exact pin (rw_exact pin (am_star_axis w (hs_laws w right).2.2.1))
      (am_rev ((rc_add_zero w zero).mp sg))
  rintro rfl
  have zero := (an_group w).cancel sg ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2 am_refl
  exact am_move w am_zero_left (am_rev zero) am_refl am_refl

#print axioms Focus
#print axioms BisectorValue
#print axioms focus_total
#print axioms focus_axis
#print axioms focus_unique
#print axioms bisector_minor
#print axioms bisector_total
#print axioms incidence_minor
#print axioms bisector_gap
#print axioms bisector_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
