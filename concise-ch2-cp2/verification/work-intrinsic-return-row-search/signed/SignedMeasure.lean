import SignedPair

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

/-- Quadrance q and point-line spread t. A null diagonal has no normalized
    reading, even though the reciprocal table still has a value at zero. -/
def hs_read (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y q t : X) :=
  ∃ i j c d r s, hs_pair Q e o sign a x a x i ∧ hs_pair Q e o sign b y b y j ∧
    hs_pair Q e o sign a x b y c ∧ hs_pair Q e o sign b y a x d ∧
    am_mul Q e o i j r ∧ am_mul Q e o c d s ∧ ¬ SameRow Q r o ∧
    hs_div Q e o s r t ∧ IntrinsicSum Q q t e

theorem hs_domain (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (rb : Aligned Q e b) :
    (∃ q t, hs_read Q e o sign a x b y q t) ↔
    (¬ hs_pair Q e o sign a x a x o) ∧ (¬ hs_pair Q e o sign b y b y o) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,xx,yy,_,_,ij,_,nr,_⟩
    exact ⟨fun zero => nr ((am_zero w ij).mpr (.inl (hs_unique w xx zero))),
      fun zero => nr ((am_zero w ij).mpr (.inr (hs_unique w yy zero)))⟩
  rintro ⟨nx,ny⟩
  obtain ⟨i,xx⟩ := hs_total w sign ra ra x x
  obtain ⟨j,yy⟩ := hs_total w sign rb rb y y
  obtain ⟨c,xy⟩ := hs_total w sign ra rb x y
  obtain ⟨d,yx⟩ := hs_total w sign rb ra y x
  obtain ⟨r,ij,_⟩ := am_total w (hs_axis w xx) j
  obtain ⟨s,cd,_⟩ := am_total w (hs_axis w xy) d
  have nr := aq_live w ij (fun h => nx ((hs_zero w xx).mp h)) (fun h => ny ((hs_zero w yy).mp h))
  obtain ⟨t,div,_⟩ := hs_div_total w (am_closed w cd (hs_axis w yx)) (am_closed w ij (hs_axis w yy))
  obtain ⟨q,sum⟩ := (an_group w).reversible.onto t e
  exact ⟨q,t,i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,an_swap w sum⟩

theorem hs_read_unique (w : rw_marked Q e o f M D P)
    (h : hs_read Q e o sign a x b y q t) (g : hs_read Q e o sign a x b y u v) :
    SameRow Q q u ∧ SameRow Q t v := by
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,ij,cd,_,div,sum⟩ := h
  obtain ⟨_,_,_,_,_,_,aa,bb,ab,ba,kl,mn,_,frac,add⟩ := g
  have eq := hs_div_unique w div frac
    (am_congr w cd mn (hs_unique w xy ab) (hs_unique w yx ba))
    (am_congr w ij kl (hs_unique w xx aa) (hs_unique w yy bb))
  exact ⟨(an_group w).cancel (an_swap w ((ag_rows w am_refl eq am_refl).mp sum))
    (an_swap w add) am_refl,eq⟩

theorem hs_read_swap (w : rw_marked Q e o f M D P)
    (h : hs_read Q e o sign a x b y q t) : hs_read Q e o sign b y a x q t := by
  obtain ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,sum⟩ := h
  exact ⟨j,i,d,c,r,s,yy,xx,yx,xy,aq_comm w ij (hs_axis w yy),
    aq_comm w cd (hs_axis w yx),nr,div,sum⟩

theorem hs_incident (w : rw_marked Q e o f M D P)
    (h : hs_read Q e o sign a x b y q t) :
    SameRow Q t o ↔ hs_pair Q e o sign a x b y o := by
  obtain ⟨_,_,_,_,_,_,_,_,xy,yx,_,cd,nr,div,_⟩ := h
  have z := aq_star_zero w (hs_adjoint w xy yx)
  refine Iff.trans (hs_div_zero w div) ?_
  constructor
  · intro hit
    have zero := (am_zero w cd).mp (hit.resolve_right nr)
    exact (hs_zero w xy).mp (zero.elim id z.mp)
  exact fun inc => .inl ((am_zero w cd).mpr (.inl (hs_unique w xy inc)))

theorem hs_laws (w : rw_marked Q e o f M D P)
    (h : hs_read Q e o sign a x b y q t) :
    IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
    (SameRow Q t o ↔ hs_pair Q e o sign a x b y o) ∧
    (SameRow Q q e ↔ hs_pair Q e o sign a x b y o) := by
  have inc := hs_incident w h
  obtain ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,sum⟩ := h
  have g := an_group w
  have sr := ac_star_product w (hs_adjoint w xx xx) (hs_adjoint w yy yy) ij ij
  have ss := am_anti w (hs_adjoint w xy yx) (hs_adjoint w yx xy) cd cd
  have rt := ad_axis w ((hs_div_exact w (am_closed w ij (hs_axis w yy)) nr).mp div)
  obtain ⟨_,inv,mul⟩ := div
  have tt := ac_star_product w ss (ac_star_recip w sr inv inv) mul mul
  have rq := az_diff_axis w rt am_unit (an_swap w sum)
  obtain ⟨k,_,qk,_⟩ := am_star_total w rq
  obtain ⟨l,kt⟩ := g.reversible.toProbeSum.total k t
  have el := am_star_congr w am_star_one (ap_star_add w qk tt sum kt) am_refl
  have qeq := g.cancel (an_swap w sum) (an_swap w kt) el
  refine ⟨sum,am_star_move w qk am_refl (am_rev qeq),tt,inc,?_⟩
  apply Iff.trans _ inc
  have eo := (g.reversible.toProbeSum.zero g.origin e).2
  exact ⟨fun z => g.cancel ((ag_rows w z am_refl am_refl).mp sum) eo am_refl,
    fun z => g.cancel (an_swap w ((ag_rows w am_refl z am_refl).mp sum)) (an_swap w eo) am_refl⟩

/-- Any representatives of the four entries give the same ratios.
    The missing part of r after subtracting s is the Gram determinant. -/
theorem hs_gram (w : rw_marked Q e o f M D P)
    (h : hs_read Q e o sign a x b y q t)
    (xx : hs_pair Q e o sign a x a x i) (yy : hs_pair Q e o sign b y b y j)
    (xy : hs_pair Q e o sign a x b y c) (yx : hs_pair Q e o sign b y a x d)
    (ij : am_mul Q e o i j r) (cd : am_mul Q e o c d s) :
    ¬ SameRow Q r o ∧ am_mul Q e o t r s ∧
      ∃ z, IntrinsicSum Q z s r ∧ hs_div Q e o z r q := by
  obtain ⟨_,_,_,_,_,_,xx',yy',xy',yx',ij',cd',n,div,sum⟩ := h
  have rr := am_congr w ij' ij (hs_unique w xx' xx) (hs_unique w yy' yy)
  have ss := am_congr w cd' cd (hs_unique w xy' xy) (hs_unique w yx' yx)
  have tr := am_move w ((hs_div_exact w (am_closed w ij' (hs_axis w yy')) n).mp div)
    am_refl rr ss
  have nr : ¬ SameRow Q r o := fun z => n (am_trans rr z)
  have rq := az_diff_axis w (ad_axis w tr) am_unit (an_swap w sum)
  obtain ⟨z,qr,_⟩ := am_total w rq r
  exact ⟨nr,tr,z,ad_right w (an_group w) sum qr tr am_one_left,
    (hs_div_exact w (am_closed w ij (hs_axis w yy)) nr).mpr qr⟩

/-- Setting the leading homogeneous coordinates to zero recovers the
    original positive pairing on the two-dimensional plane. -/
theorem hs_plane (w : rw_marked Q e o f M D P) :
    hs_pair Q e o true o x o y r ↔ ap_value Q e o x y r := by
  have lift {z : X} (h : ap_value Q e o x y z) : hs_pair Q e o true o x o y z :=
    ⟨o,o,z,z,am_star_zero,am_zero_left,h,am_refl,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩
  refine ⟨?_,lift⟩
  intro pair
  obtain ⟨_,h,_⟩ := ap_total w x y
  exact ap_compat w h am_refl am_refl (hs_unique w (lift h) pair)

theorem hs_plane_read (w : rw_marked Q e o f M D P) :
    hs_read Q e o true o x o y q t ↔ aq_read Q e o x y q t := by
  constructor
  · rintro ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,div,sum⟩
    exact ⟨i,j,c,d,r,s,(hs_plane w).mp xx,(hs_plane w).mp yy,(hs_plane w).mp xy,
      (hs_plane w).mp yx,ij,cd,nr,sum,(hs_div_exact w (am_closed w ij (hs_axis w yy)) nr).mp div⟩
  rintro ⟨i,j,c,d,r,s,xx,yy,xy,yx,ij,cd,nr,sum,mul⟩
  exact ⟨i,j,c,d,r,s,(hs_plane w).mpr xx,(hs_plane w).mpr yy,(hs_plane w).mpr xy,
    (hs_plane w).mpr yx,ij,cd,nr,(hs_div_exact w (am_closed w ij yy.1) nr).mpr mul,sum⟩

#print axioms hs_read
#print axioms hs_domain
#print axioms hs_read_unique
#print axioms hs_read_swap
#print axioms hs_incident
#print axioms hs_laws
#print axioms hs_gram
#print axioms hs_plane
#print axioms hs_plane_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
