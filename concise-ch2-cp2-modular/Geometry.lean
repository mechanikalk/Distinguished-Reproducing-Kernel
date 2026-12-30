import Signs

run_cmd ProofLoader.load "Geometry"

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Equal readings against a common probe kill the difference. -/
theorem hs_probe_difference (w : rw_marked Q e o f M D P)
    (xd : IntrinsicSum Q x d z) (xy : ap_value Q e o x y a) (zy : ap_value Q e o z y a) :
    ap_value Q e o d y o := by
  obtain ⟨b,dy,_⟩ := ap_total w d y
  have g := an_group w
  obtain ⟨_,ab⟩ := g.reversible.toProbeSum.total a b
  have eq := ap_unique w (ap_add w xy dy xd ab) zy
  exact ap_compat w dy am_refl am_refl (g.cancel ab (g.reversible.toProbeSum.zero g.origin a).2 eq)

/-- A repeated Gram row determines the same point, by anisotropy of
    the plane. There is no nonzero requirement on either point. -/
theorem hs_probe_identify (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yx : ap_value Q e o y x a)
    (xy : ap_value Q e o x y b) (yy : ap_value Q e o y y b) : SameRow Q x y := by
  have g := an_group w
  obtain ⟨d,xd⟩ := g.reversible.onto x y
  have dx := hs_probe_difference w xd xx yx
  have dy := hs_probe_difference w xd xy yy
  have dd := hs_probe_difference w xd (ap_swap w dx am_star_zero) (ap_swap w dy am_star_zero)
  have eq := (ah_anisotropic w dd).mp am_refl
  exact g.single (g.reversible.toProbeSum.zero g.origin x).2 ((ag_rows w am_refl eq am_refl).mp xd)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Division on recovered scalars. The zero denominator uses the convention
    of the reciprocal table. It is excluded from geometric normalization. -/
def hs_div (Q : X → X → Prop) (e o a b t : X) :=
  ∃ i, ac_recip Q e o b i ∧ am_mul Q e o a i t

theorem hs_div_zero (w : rw_marked Q e o f M D P) (h : hs_div Q e o a b t) :
    SameRow Q t o ↔ SameRow Q a o ∨ SameRow Q b o := by
  obtain ⟨_,inv,prod⟩ := h
  have eq := ac_recip_zero w inv
  exact (am_zero w prod).trans
    ⟨fun r => r.elim Or.inl (fun z => .inr (eq.mp z)),
     fun r => r.elim Or.inl (fun z => .inr (eq.mpr z))⟩

theorem hs_div_unique (w : rw_marked Q e o f M D P)
    (h : hs_div Q e o a b t) (g : hs_div Q e o c d u)
    (ac : SameRow Q a c) (bd : SameRow Q b d) : SameRow Q t u := by
  obtain ⟨_,i,mul⟩ := h
  obtain ⟨_,j,prod⟩ := g
  exact am_congr w mul prod ac (ac_recip_unique w i j bd)

theorem hs_div_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ t, hs_div Q e o a b t ∧ Aligned Q e t := by
  obtain ⟨i,h⟩ := ac_recip_total w rb
  have ri : Aligned Q e i := by
    rcases h with ⟨_,z⟩|inv
    · exact am_along (am_null w) (am_rev z)
    exact ad_axis w (am_reverse w inv)
  obtain ⟨t,mul,_⟩ := am_total w ra i
  exact ⟨t,⟨i,h,mul⟩,am_closed w mul ri⟩

theorem hs_div_exact (w : rw_marked Q e o f M D P)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    hs_div Q e o a b t ↔ am_mul Q e o t b a := by
  constructor
  · rintro ⟨i,h,mul⟩
    have bi := h.resolve_left (fun z => nb z.1)
    exact am_compose w mul (am_reverse w bi) (am_one_right w (ad_axis w mul))
  intro m
  obtain ⟨i,_,_,_,bi,_⟩ := am_inverse w rb nb
  exact ⟨i,.inr bi,am_compose w m bi (am_one_right w (ad_axis w m))⟩

theorem hs_sign_total (w : rw_marked Q e o f M D P) (sign : Bool) (a : X) :
    ∃ b, hs_sign Q o sign a b := by
  cases sign with
  | true => exact ⟨a,am_refl⟩
  | false =>
    obtain ⟨b,h,_⟩ := (an_group w).inverse a
    exact ⟨b,h⟩

theorem hs_sign_unique (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) (g : hs_sign Q o sign c d)
    (ac : SameRow Q a c) : SameRow Q b d := by
  cases sign with
  | true => exact am_trans (am_rev h) (am_trans ac g)
  | false => exact an_unique w ((ag_rows w ac am_refl am_refl).mp h) g

theorem hs_sign_zero (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) : SameRow Q b o ↔ SameRow Q a o := by
  cases sign with
  | true => exact ⟨am_trans h,am_trans (am_rev h)⟩
  | false =>
    have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    exact ⟨fun r => an_unique w (an_swap w ((ag_rows w am_refl r am_refl).mp h)) z,
      fun r => an_unique w ((ag_rows w r am_refl am_refl).mp h) z⟩

theorem hs_sign_axis (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (h : hs_sign Q o sign a b) : Aligned Q e b := by
  cases sign with
  | true => exact am_along ra h
  | false => exact az_diff_axis w ra (am_null w) h

/-- Homogeneous pairing on a scalar and a plane row in each argument.
    At the unit this reads 1 + h(x,y) or 1 − h(x,y). -/
def hs_pair (Q : X → X → Prop) (e o : X) (sign : Bool) (a x b y r : X) :=
  ∃ i u v t, am_star Q e o b i ∧ am_mul Q e o a i u ∧ ap_value Q e o x y v ∧
    hs_sign Q o sign v t ∧ IntrinsicSum Q u t r

theorem hs_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (x y : X) :
    ∃ r, hs_pair Q e o sign a x b y r := by
  obtain ⟨i,_,bi,_⟩ := am_star_total w rb
  obtain ⟨u,ai,_⟩ := am_total w ra i
  obtain ⟨v,xy,_⟩ := ap_total w x y
  obtain ⟨t,vt⟩ := hs_sign_total w sign v
  obtain ⟨r,ut⟩ := (an_group w).reversible.toProbeSum.total u t
  exact ⟨r,i,u,v,t,bi,ai,xy,vt,ut⟩

theorem hs_axis (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) : Aligned Q e r := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  exact an_sum_axis w (am_closed w ai (am_star_axis w (am_star_rev w bi)))
    (hs_sign_axis w xy.1 vt) ut

theorem hs_unique (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (k : hs_pair Q e o sign a x b y s) :
    SameRow Q r s := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  obtain ⟨_,_,_,_,bj,aj,yx,ls,sum⟩ := k
  have first := am_congr w ai aj am_refl (am_star_congr w bi bj am_refl)
  have last := hs_sign_unique w vt ls (ap_unique w xy yx)
  exact (an_group w).single ((ag_rows w first last am_refl).mp ut) sum

theorem hs_zero (w : rw_marked Q e o f M D P) (h : hs_pair Q e o sign a x b y r) :
    SameRow Q r o ↔ hs_pair Q e o sign a x b y o := by
  refine ⟨?_,hs_unique w h⟩
  intro zero
  obtain ⟨i,u,v,t,bi,ai,xy,vt,ut⟩ := h
  exact ⟨i,u,v,t,bi,ai,xy,vt,(ag_rows w am_refl am_refl zero).mp ut⟩

theorem hs_adjoint (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (k : hs_pair Q e o sign b y a x s) :
    am_star Q e o r s := by
  obtain ⟨_,_,_,_,bi,ai,xy,vt,ut⟩ := h
  obtain ⟨_,_,_,_,aj,bj,yx,ls,sum⟩ := k
  exact ap_star_add w (am_anti w aj (am_star_rev w bi) ai bj)
    (hs_sign_star w (aq_star w xy yx) vt ls) ut sum

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {a' b' x' y' : X}

theorem hs_sign_scale (w : rw_marked Q e o f M D P) (h : hs_sign Q o sign a b)
    (la : am_mul Q e o l a x) (lb : am_mul Q e o l b y) : hs_sign Q o sign x y := by
  cases sign with
  | true => exact am_congr w la lb am_refl h
  | false => exact ag_distrib w h la lb (am_zero_right w (ad_axis w la))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {a' b' c' d' k' u' v' : X}

theorem hs_reverse_sign (w : rw_marked Q e o f M D P)
    (h : hs_sign Q o sign a b) : hs_sign Q o sign b a := by
  cases sign with
  | true => exact am_rev h
  | false => exact an_swap w h

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Evaluate the homogeneous form at the affine unit, retaining its sign. -/
theorem hs_affine (w : rw_marked Q e o f M D P) :
    hs_pair Q e o sign e x e y r ↔
      ∃ a b, ap_value Q e o x y a ∧ hs_sign Q o sign a b ∧ IntrinsicSum Q e b r := by
  constructor
  · rintro ⟨_,_,a,b,ei,m,xy,ab,sum⟩
    have ie := am_star_congr w ei am_star_one am_refl
    have ue := am_congr w m am_one_left am_refl ie
    exact ⟨a,b,xy,ab,(ag_rows w ue am_refl am_refl).mp sum⟩
  rintro ⟨a,b,xy,ab,sum⟩
  exact ⟨e,e,a,b,am_star_one,am_one_left,xy,ab,sum⟩

def hs_cube (Q : X → X → Prop) (e o r z : X) :=
  ∃ t, am_mul Q e o r r t ∧ am_mul Q e o r t z

theorem hs_cube_zero (w : rw_marked Q e o f M D P) (h : hs_cube Q e o r z) :
    SameRow Q z o ↔ SameRow Q r o := by
  obtain ⟨_,sq,p⟩ := h
  exact ⟨fun zero => ((am_zero w p).mp zero).elim id
    (fun s => ((am_zero w sq).mp s).elim id id),
    fun zero => (am_zero w p).mpr (.inl zero)⟩

theorem hs_partner (w : rw_marked Q e o f M D P) :
    ac_partner Q e o x y z ↔
      ∃ r t, hs_pair Q e o false e x e y r ∧ hs_cube Q e o r t ∧ ac_recip Q e o t z := by
  constructor
  · rintro ⟨a,b,t,xy,ab,⟨r,u,eb,sq,p⟩,inv⟩
    exact ⟨r,t,(hs_affine w).mpr ⟨a,b,xy,ab,eb⟩,⟨u,sq,p⟩,inv⟩
  rintro ⟨r,t,h,⟨u,sq,p⟩,inv⟩
  obtain ⟨a,b,xy,ab,eb⟩ := (hs_affine w).mp h
  exact ⟨a,b,t,xy,ab,⟨r,u,eb,sq,p⟩,inv⟩

theorem hs_partner_zero (w : rw_marked Q e o f M D P) :
    ac_partner Q e o x y o ↔ hs_pair Q e o false e x e y o := by
  refine Iff.trans (hs_partner w) ?_
  constructor
  · rintro ⟨_,_,h,p,inv⟩
    exact (hs_zero w h).mp ((hs_cube_zero w p).mp ((ac_recip_zero w inv).mp am_refl))
  exact fun h => ⟨o,o,h,⟨o,am_zero_left,am_zero_left⟩,.inl ⟨am_refl,am_refl⟩⟩

end

section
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

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- Three scalar rows, compared coordinate by coordinate. -/
def hp_axes (Q : X → X → Prop) (e : X) (A : X × X × X) :=
  Aligned Q e A.1 ∧ Aligned Q e A.2.1 ∧ Aligned Q e A.2.2

def hp_same (Q : X → X → Prop) (A B : X × X × X) :=
  SameRow Q A.1 B.1 ∧ SameRow Q A.2.1 B.2.1 ∧ SameRow Q A.2.2 B.2.2

/-- The last two coordinates are the coefficients of e and f. -/
def hp_coords (Q : X → X → Prop) (e o f : X) (A : X × X × X) (x : X) :=
  hp_axes Q e A ∧ ∃ z, am_mul Q e o A.2.2 f z ∧ IntrinsicSum Q A.2.1 z x

theorem hp_coords_total (w : rw_marked Q e o f M D P) (h : hp_axes Q e A) :
    ∃ x, hp_coords Q e o f A x := by
  obtain ⟨z,bf,_⟩ := am_total w h.2.2 f
  obtain ⟨x,sum⟩ := (an_group w).reversible.toProbeSum.total A.2.1 z
  exact ⟨x,h,z,bf,sum⟩

theorem hp_resolve (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) (x : X) :
    ∃ b c, hp_coords Q e o f (a,b,c) x := by
  obtain ⟨b,c,z,rb,rc,cf,sum⟩ := av_coordinates w x
  exact ⟨b,c,⟨ra,rb,rc⟩,z,cf,sum⟩

/-- r = a*y - b*x. -/
def hp_minor (Q : X → X → Prop) (e o a b x y r : X) :=
  ∃ p q, am_mul Q e o a y p ∧ am_mul Q e o b x q ∧ IntrinsicSum Q q r p

def hp_wedge (Q : X → X → Prop) (e o : X) (A B C : X × X × X) :=
  hp_minor Q e o A.2.1 A.2.2 B.2.1 B.2.2 C.1 ∧
  hp_minor Q e o A.2.2 A.1 B.2.2 B.1 C.2.1 ∧
  hp_minor Q e o A.1 A.2.1 B.1 B.2.1 C.2.2

theorem hp_minor_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (x y : X) :
    ∃ r, hp_minor Q e o a b x y r := by
  obtain ⟨p,ay,_⟩ := am_total w ra y
  obtain ⟨q,bx,_⟩ := am_total w rb x
  obtain ⟨r,sum⟩ := (an_group w).reversible.onto q p
  exact ⟨r,p,q,ay,bx,sum⟩

theorem hp_minor_axis (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ry : Aligned Q e y)
    (h : hp_minor Q e o a b x y r) : Aligned Q e r := by
  obtain ⟨_,_,ay,bx,sum⟩ := h
  exact az_diff_axis w (am_closed w bx rx) (am_closed w ay ry) sum

theorem hp_minor_unique (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o a b x y s) : SameRow Q r s := by
  obtain ⟨_,_,ay,bx,sum⟩ := h
  obtain ⟨_,_,ay',bx',sum'⟩ := g
  exact (an_group w).cancel ((ag_rows w (am_congr w bx bx' am_refl am_refl)
    am_refl am_refl).mp sum) sum' (am_congr w ay ay' am_refl am_refl)

theorem hp_total (w : rw_marked Q e o f M D P) (h : hp_axes Q e A) (B : X × X × X) :
    ∃ C, hp_wedge Q e o A B C := by
  obtain ⟨i,u⟩ := hp_minor_total w h.2.1 h.2.2 B.2.1 B.2.2
  obtain ⟨j,v⟩ := hp_minor_total w h.2.2 h.1 B.2.2 B.1
  obtain ⟨k,t⟩ := hp_minor_total w h.1 h.2.1 B.1 B.2.1
  exact ⟨(i,j,k),u,v,t⟩

theorem hp_wedge_axes (w : rw_marked Q e o f M D P) (b' : hp_axes Q e B)
    (h : hp_wedge Q e o A B C) : hp_axes Q e C :=
  ⟨hp_minor_axis w b'.2.1 b'.2.2 h.1,hp_minor_axis w b'.2.2 b'.1 h.2.1,
   hp_minor_axis w b'.1 b'.2.1 h.2.2⟩

/-- Conjugate the three minors and apply the sign on the last two entries. -/
def hp_correct (Q : X → X → Prop) (e o : X) (sign : Bool) (C T : X × X × X) :=
  ∃ i j, am_star Q e o C.1 T.1 ∧ am_star Q e o C.2.1 i ∧ am_star Q e o C.2.2 j ∧
    hs_sign Q o sign i T.2.1 ∧ hs_sign Q o sign j T.2.2

theorem hp_correct_total (w : rw_marked Q e o f M D P) (sign : Bool) (h : hp_axes Q e C) :
    ∃ T, hp_correct Q e o sign C T ∧ hp_axes Q e T := by
  obtain ⟨a,ra,ca,_⟩ := am_star_total w h.1
  obtain ⟨i,ri,di,_⟩ := am_star_total w h.2.1
  obtain ⟨j,rj,ej,_⟩ := am_star_total w h.2.2
  obtain ⟨b,ib⟩ := hs_sign_total w sign i
  obtain ⟨c,jc⟩ := hs_sign_total w sign j
  exact ⟨(a,b,c),⟨i,j,ca,di,ej,ib,jc⟩,ra,hs_sign_axis w ri ib,hs_sign_axis w rj jc⟩

theorem hp_zero (w : rw_marked Q e o f M D P) (h : hp_correct Q e o sign C T) :
    hp_same Q T (o,o,o) ↔ hp_same Q C (o,o,o) := by
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := h
  have l := aq_star_zero w ca
  have m' := (hs_sign_zero w ib).trans (aq_star_zero w di)
  have r' := (hs_sign_zero w jc).trans (aq_star_zero w ej)
  exact ⟨fun z => ⟨l.mp z.1,m'.mp z.2.1,r'.mp z.2.2⟩,
    fun z => ⟨l.mpr z.1,m'.mpr z.2.1,r'.mpr z.2.2⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Distinct scalars with equal cubes satisfy c² + cd + d² = 0.
    Express the result as (c+d)² = cd to compare it with the ball bound. -/
theorem hs_equal_cubes (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o c r) (g : hs_cube Q e o d s)
    (ne : ¬ SameRow Q c d) (rs : SameRow Q r s)
    (sum : IntrinsicSum Q c d k) (cd : am_mul Q e o c d p) :
    am_mul Q e o k k p := by
  obtain ⟨a,cc,ca⟩ := h
  obtain ⟨b,dd,db⟩ := g
  have rc := ad_axis w cc
  have rd := ad_axis w dd
  have dc := aq_comm w cd rd
  have rk := an_sum_axis w rc rd sum
  obtain ⟨u,ck,_⟩ := am_total w rc k
  obtain ⟨v,dk,_⟩ := am_total w rd k
  have ap := ag_distrib w sum cc cd ck
  have pb := ag_distrib w sum dc dd dk
  obtain ⟨t,ut⟩ := (an_group w).reversible.toProbeSum.total u b
  have rt := an_sum_axis w (am_closed w ck rk) (am_closed w dd rd) ut
  obtain ⟨m,da,_⟩ := am_total w rd a
  obtain ⟨n,dp,_⟩ := am_total w rd p
  obtain ⟨_,cp,_⟩ := am_total w rc p
  obtain ⟨_,cb,_⟩ := am_total w rc b
  have pm := az_actions w (ap_star_add w) dc cp cc da
  have bn := az_actions w (ap_star_add w) dd cb cd dp
  obtain ⟨_,cu,_⟩ := am_total w rc u
  obtain ⟨_,du,_⟩ := am_total w rd u
  obtain ⟨_,ct,_⟩ := am_total w rc t
  obtain ⟨_,dt,_⟩ := am_total w rd t
  have rm := ag_distrib w ap ca (am_move w cp am_refl am_refl pm) cu
  have mn := ag_distrib w ap da dp du
  have cn := ag_distrib w ut cu (am_move w cb am_refl am_refl bn) ct
  have eq := (an_group w).single
    ((ag_rows w rs am_refl am_refl).mp (az_rotate w rm mn cn))
    (an_swap w (ag_distrib w ut du db dt))
  have zero := (ro_cases w t).resolve_right (fun nt => ne
    ((am_cancel w nt (aq_comm w ct rt) (aq_comm w dt rt)).mpr eq))
  have uv := az_rotate w ((ag_rows w am_refl am_refl zero).mp ut) (an_swap w pb)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).1
  obtain ⟨_,kk,_⟩ := am_total w rk k
  exact am_move w kk am_refl am_refl
    ((an_group w).single (ad_right w (an_group w) sum ck dk kk) uv)

theorem hs_inverse_flip (w : rw_marked Q e o f M D P)
    (h : ac_recip Q e o a b) : ac_recip Q e o b a := by
  rcases h with ⟨ao,bo⟩|mul
  · exact .inl ⟨bo,ao⟩
  exact .inr (am_reverse w mul)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- A minor vanishes when its two products have a common output row. -/
theorem hp_balance (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) :
    SameRow Q r o ↔ ∃ p, am_mul Q e o a y p ∧ am_mul Q e o b x p := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  have g := an_group w
  have qo := (g.reversible.toProbeSum.zero g.origin q).2
  constructor
  · intro z
    have pq := g.single ((ag_rows w am_refl z am_refl).mp sum) qo
    exact ⟨q,am_move w ay am_refl am_refl pq,bx⟩
  rintro ⟨u,au,bu⟩
  have pu := am_congr w ay au am_refl am_refl
  have qu := am_congr w bx bu am_refl am_refl
  exact g.cancel sum qo (am_trans pu (am_rev qu))

theorem hp_pivot (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (ka : am_mul Q e o k a x) (ay : am_mul Q e o a y p) (bx : am_mul Q e o b x p) :
    am_mul Q e o k b y := by
  obtain ⟨t,kt,_⟩ := am_total w (ad_axis w ka) b
  obtain ⟨u,au,_⟩ := am_total w ra t
  have xb := am_compose w (aq_comm w ka ra) kt au
  have up := am_congr w xb (aq_comm w bx (am_closed w ka ra)) am_refl am_refl
  exact am_move w kt am_refl am_refl ((am_cancel w na au ay).mpr up)

theorem hp_multiple (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (ka : am_mul Q e o k a x) (kb : am_mul Q e o k b y)
    (h : hp_minor Q e o a b x y r) : SameRow Q r o := by
  obtain ⟨p,ay,_⟩ := am_total w ra y
  have xb := am_compose w (aq_comm w ka ra) kb ay
  apply (hp_balance w h).mpr
  obtain ⟨_,_,_,bx,_⟩ := h
  exact ⟨p,ay,aq_comm w xb (ad_axis w bx)⟩

theorem hp_blank (w : rw_marked Q e o f M D P)
    (na : SameRow Q a o) (nb : SameRow Q b o) (h : hp_minor Q e o a b x y r) :
    SameRow Q r o :=
  (hp_balance w h).mpr ⟨o,.inl ⟨na,am_refl⟩,.inl ⟨nb,am_refl⟩⟩

/-- Any nonzero coordinate suffices as a pivot. The disjunction includes
    the case in which the entire first triple is zero. -/
theorem hp_dependence (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (h : hp_wedge Q e o A B C) :
    hp_same Q C (o,o,o) ↔ hp_same Q A (o,o,o) ∨
      ∃ k, am_mul Q e o k A.1 B.1 ∧ am_mul Q e o k A.2.1 B.2.1 ∧
        am_mul Q e o k A.2.2 B.2.2 := by
  constructor
  · intro z
    obtain ⟨p,bz,cy⟩ := (hp_balance w h.1).mp z.1
    obtain ⟨q,cx,az⟩ := (hp_balance w h.2.1).mp z.2.1
    obtain ⟨r,ay,bx⟩ := (hp_balance w h.2.2).mp z.2.2
    rcases ro_cases w A.1 with a0|na
    · rcases ro_cases w A.2.1 with b0|nb
      · rcases ro_cases w A.2.2 with c0|nc
        · exact .inl ⟨a0,b0,c0⟩
        obtain ⟨k,kc⟩ := ap_divide w ha.2.2 hb.2.2 nc
        exact .inr ⟨k,hp_pivot w ha.2.2 nc kc cx az,hp_pivot w ha.2.2 nc kc cy bz,kc⟩
      obtain ⟨k,kb⟩ := ap_divide w ha.2.1 hb.2.1 nb
      exact .inr ⟨k,hp_pivot w ha.2.1 nb kb bx ay,kb,hp_pivot w ha.2.1 nb kb bz cy⟩
    obtain ⟨k,ka⟩ := ap_divide w ha.1 hb.1 na
    exact .inr ⟨k,ka,hp_pivot w ha.1 na ka ay bx,hp_pivot w ha.1 na ka az cx⟩
  rintro (zero|⟨_,ka,kb,kc⟩)
  · exact ⟨hp_blank w zero.2.1 zero.2.2 h.1,hp_blank w zero.2.2 zero.1 h.2.1,
      hp_blank w zero.1 zero.2.1 h.2.2⟩
  exact ⟨hp_multiple w ha.2.1 kb kc h.1,hp_multiple w ha.2.2 kc ka h.2.1,
    hp_multiple w ha.1 ka kb h.2.2⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- Alternating minors are additive in each row. The output representatives
    are specified by the same intrinsic sum used for the inputs. -/
theorem hp_minor_left (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o c d x y s)
    (ac : IntrinsicSum Q a c i) (bd : IntrinsicSum Q b d j)
    (rs : IntrinsicSum Q r s t) : hp_minor Q e o i j x y t := by
  obtain ⟨_,_,ay,bx,qr⟩ := h
  obtain ⟨_,_,cy,dx,vs⟩ := g
  obtain ⟨p,iy,_⟩ := am_total w (an_sum_axis w (ad_axis w ay) (ad_axis w cy) ac) y
  obtain ⟨q,jx,_⟩ := am_total w (an_sum_axis w (ad_axis w bx) (ad_axis w dx) bd) x
  exact ⟨p,q,iy,jx,raq_medial w qr vs (ad_right w (an_group w) bd bx dx jx) rs
    (ad_right w (an_group w) ac ay cy iy)⟩

theorem hp_minor_right (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (g : hp_minor Q e o a b u v s)
    (xu : IntrinsicSum Q x u i) (yv : IntrinsicSum Q y v j)
    (rs : IntrinsicSum Q r s t) : hp_minor Q e o a b i j t := by
  obtain ⟨_,_,ay,bx,qr⟩ := h
  obtain ⟨_,_,av,bu,vs⟩ := g
  obtain ⟨p,aj,_⟩ := am_total w (ad_axis w ay) j
  obtain ⟨q,bi,_⟩ := am_total w (ad_axis w bx) i
  exact ⟨p,q,aj,bi,raq_medial w qr vs (ag_distrib w xu bx bu bi) rs
    (ag_distrib w yv ay av aj)⟩

theorem hp_minor_scale (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r) (lk : am_mul Q e o l k m)
    (la : am_mul Q e o l a i) (lb : am_mul Q e o l b j)
    (kx : am_mul Q e o k x u) (ky : am_mul Q e o k y v)
    (mr : am_mul Q e o m r t) : hp_minor Q e o i j u v t := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  obtain ⟨s,mp,_⟩ := am_total w (ad_axis w mr) p
  obtain ⟨z,mq,_⟩ := am_total w (ad_axis w mr) q
  exact ⟨s,z,aq_quad w lk ay la ky mp,aq_quad w lk bx lb kx mq,
    ag_distrib w sum mq mr mp⟩

theorem hp_minor_self (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b)
    (la : am_mul Q e o l a i) (lb : am_mul Q e o l b j)
    (ka : am_mul Q e o k a u) (kb : am_mul Q e o k b v) :
    hp_minor Q e o i j u v o := by
  obtain ⟨p,ab,_⟩ := am_total w ra b
  obtain ⟨m,lk,_⟩ := am_total w (ad_axis w la) k
  have g := an_group w
  have zero : hp_minor Q e o a b a b o :=
    ⟨p,p,ab,aq_comm w ab rb,(g.reversible.toProbeSum.zero g.origin p).2⟩
  exact hp_minor_scale w zero lk la lb ka kb (am_zero_right w (am_closed w lk (ad_axis w ka)))

theorem hp_transpose (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (h : hp_minor Q e o a b x y r) :
    hp_minor Q e o a x b y r := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  exact ⟨p,q,ay,aq_comm w bx rx,sum⟩

/-- Pair the two off-diagonal terms of a determinant expansion. The
    negative contribution is obtained by reversing the two rows. -/
theorem hp_cross_pair (w : rw_marked Q e o f M D P)
    {a₀ a₁ b₀ b₁ x₀ x₁ y₀ y₁ : X}
    (rs : Aligned Q e s) (rt : Aligned Q e t)
    (ha : hp_minor Q e o a b x y m) (hu : hp_minor Q e o u v s t n)
    (au : am_mul Q e o a u a₀) (as' : am_mul Q e o a s a₁)
    (bv : am_mul Q e o b v b₀) (bt : am_mul Q e o b t b₁)
    (xu : am_mul Q e o x u x₀) (xs : am_mul Q e o x s x₁)
    (yv : am_mul Q e o y v y₀) (yt : am_mul Q e o y t y₁)
    (mn : am_mul Q e o m n r) :
    ∃ i j, hp_minor Q e o a₀ a₁ y₀ y₁ i ∧ hp_minor Q e o b₀ b₁ x₀ x₁ j ∧
      IntrinsicSum Q i j r := by
  obtain ⟨p,q,ay,bx,sum⟩ := ha
  obtain ⟨c,d,ut,vs,dn⟩ := hu
  obtain ⟨i,pn,_⟩ := am_total w (am_closed w ay (ad_axis w yt)) n
  obtain ⟨k,qn,_⟩ := am_total w (am_closed w bx (ad_axis w xu)) n
  obtain ⟨l,nl,_⟩ := (an_group w).inverse n
  obtain ⟨j,ql,_⟩ := am_total w (ad_axis w qn) l
  have forward : hp_minor Q e o u s v t n := ⟨c,d,ut,aq_comm w vs rs,dn⟩
  have back : hp_minor Q e o v t u s l := ⟨d,c,vs,aq_comm w ut rt,ro_back w dn nl⟩
  have kj := ag_distrib w nl qn ql (am_zero_right w (ad_axis w qn))
  exact ⟨i,j,hp_minor_scale w forward ay au as' yv yt pn,
    hp_minor_scale w back bx bv bt xu xs ql,
    ro_back w (an_swap w (ad_right w (an_group w) sum qn mn pn)) kj⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- Three successive differences on a closed cycle add to zero. -/
theorem hp_cycle (w : rw_marked Q e o f M D P)
    (qi : IntrinsicSum Q q i p) (pj : IntrinsicSum Q p j r)
    (rk : IntrinsicSum Q r k q) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  have g := an_group w
  have pt := az_rotate w pj jk rk
  obtain ⟨z,iz⟩ := g.reversible.toProbeSum.total i t
  have qz := az_rotate w qi iz pt
  have zo := g.cancel qz (g.reversible.toProbeSum.zero g.origin q).2 am_refl
  exact (ag_rows w am_refl am_refl zo).mp iz

/-- Multiply the minors by the coordinates of the first input.
    The adjacent cubic terms agree by commutation of the scalar actions. -/
theorem hp_first_dot (w : rw_marked Q e o f M D P)
    (h : hp_wedge Q e o A B C)
    (ai : am_mul Q e o A.1 C.1 i) (bj : am_mul Q e o A.2.1 C.2.1 j)
    (ck : am_mul Q e o A.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  obtain ⟨⟨p,q,bz,cy,s₀⟩,⟨r,s,cx,az,s₁⟩,u,v,ay,bx,s₂⟩ := h
  obtain ⟨p',ap,_⟩ := am_total w (ad_axis w ai) p
  obtain ⟨q',aq,_⟩ := am_total w (ad_axis w ai) q
  obtain ⟨r',br,_⟩ := am_total w (ad_axis w bj) r
  obtain ⟨s',bs,_⟩ := am_total w (ad_axis w bj) s
  obtain ⟨u',cu,_⟩ := am_total w (ad_axis w ck) u
  obtain ⟨v',cv,_⟩ := am_total w (ad_axis w ck) v
  have ps := az_actions w (ap_star_add w) bz ap az bs
  have rv := az_actions w (ap_star_add w) cx br bx cv
  have uq := az_actions w (ap_star_add w) ay cu cy aq
  exact hp_cycle w (ag_distrib w s₀ aq ai ap)
    (ag_distrib w s₁ (am_move w bs am_refl am_refl (am_rev ps)) bj br)
    (ag_distrib w s₂ (am_move w cv am_refl am_refl (am_rev rv)) ck
      (am_move w cu am_refl am_refl uq)) jk

theorem hp_reflect_minor (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (ry : Aligned Q e y)
    (h : hp_minor Q e o a b x y r) : hp_minor Q e o y x b a r := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  exact ⟨p,q,aq_comm w ay ry,aq_comm w bx rx,sum⟩

/-- Exchanging the two inputs and the final two axes preserves the
    orientation. Thus the first dot calculation also gives the second. -/
theorem hp_second_dot (w : rw_marked Q e o f M D P)
    (axes : hp_axes Q e B) (h : hp_wedge Q e o A B C)
    (ai : am_mul Q e o B.1 C.1 i) (bj : am_mul Q e o B.2.1 C.2.1 j)
    (ck : am_mul Q e o B.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t) :
    IntrinsicSum Q i t o := by
  have flip : hp_wedge Q e o (B.1,B.2.2,B.2.1) (A.1,A.2.2,A.2.1) (C.1,C.2.2,C.2.1) :=
    ⟨hp_reflect_minor w axes.2.1 axes.2.2 h.1,
     hp_reflect_minor w axes.1 axes.2.1 h.2.2,
     hp_reflect_minor w axes.2.2 axes.1 h.2.1⟩
  exact hp_first_dot w flip ai ck bj (an_swap w jk)

theorem hp_sign_sum (w : rw_marked Q e o f M D P)
    (ax : hs_sign Q o sign a x) (by' : hs_sign Q o sign b y) (ab : IntrinsicSum Q a b t) :
    ∃ z, IntrinsicSum Q x y z ∧ hs_sign Q o sign z t := by
  cases sign with
  | true => exact ⟨t,(ag_rows w ax by' am_refl).mp ab,am_refl⟩
  | false =>
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨z,nz,_⟩ := am_total w (an_axis w en).1 t
    exact ⟨z,ag_distrib w ab ((an_left w en).mpr ax) ((an_left w en).mpr by') nz,
      an_swap w ((an_left w en).mp nz)⟩

/-- Evaluate the signed pairing against a corrected triple. The two sign
    changes cancel, leaving the original three-term determinant expansion. -/
theorem hp_expansion (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T)
    (ai : am_mul Q e o A.1 C.1 i) (bj : am_mul Q e o A.2.1 C.2.1 j)
    (ck : am_mul Q e o A.2.2 C.2.2 k) (jk : IntrinsicSum Q j k t)
    (sum : IntrinsicSum Q i t r) : hs_pair Q e o sign A.1 x T.1 z r := by
  obtain ⟨ha,_,af,ax⟩ := xa
  obtain ⟨_,_,tf,tz⟩ := zt
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := ct
  obtain ⟨u,du⟩ := hs_sign_total w sign C.2.1
  obtain ⟨v,ev⟩ := hs_sign_total w sign C.2.2
  have bu := hs_sign_star w (am_star_rev w di) ib du
  have cv := hs_sign_star w (am_star_rev w ej) jc ev
  obtain ⟨p,bp,_⟩ := am_total w ha.2.1 u
  obtain ⟨q,cq,_⟩ := am_total w ha.2.2 v
  obtain ⟨h,pq,ht⟩ := hp_sign_sum w (hs_sign_scale w du bj bp) (hs_sign_scale w ev ck cq) jk
  exact ⟨C.1,i,h,t,am_star_rev w ca,ai,ap_formula w ax af tz tf bu cv bp cq pq,ht,sum⟩

theorem hp_incidence (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) (zt : hp_coords Q e o f T z)
    (h : hp_wedge Q e o A B C) (ct : hp_correct Q e o sign C T) :
    hs_pair Q e o sign A.1 x T.1 z o ∧ hs_pair Q e o sign B.1 y T.1 z o := by
  have eval {U : X × X × X} {v : X} (vu : hp_coords Q e o f U v)
      (zero : ∀ {i j k t : X}, am_mul Q e o U.1 C.1 i → am_mul Q e o U.2.1 C.2.1 j →
        am_mul Q e o U.2.2 C.2.2 k → IntrinsicSum Q j k t → IntrinsicSum Q i t o) :
      hs_pair Q e o sign U.1 v T.1 z o := by
    obtain ⟨i,ai,_⟩ := am_total w vu.1.1 C.1
    obtain ⟨j,bj,_⟩ := am_total w vu.1.2.1 C.2.1
    obtain ⟨k,ck,_⟩ := am_total w vu.1.2.2 C.2.2
    obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
    exact hp_expansion w vu zt ct ai bj ck jk (zero ai bj ck jk)
  exact ⟨eval xa (hp_first_dot w h),eval yb (hp_second_dot w yb.1 h)⟩

theorem hp_construct (w : rw_marked Q e o f M D P) (sign : Bool)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) :
    ∃ C T z, hp_wedge Q e o A B C ∧ hp_correct Q e o sign C T ∧ hp_coords Q e o f T z ∧
      hs_pair Q e o sign A.1 x T.1 z o ∧ hs_pair Q e o sign B.1 y T.1 z o ∧
      (hp_same Q T (o,o,o) ↔ hp_same Q C (o,o,o)) := by
  obtain ⟨C,h⟩ := hp_total w xa.1 B
  obtain ⟨T,ct,axes⟩ := hp_correct_total w sign (hp_wedge_axes w yb.1 h)
  obtain ⟨z,zt⟩ := hp_coords_total w axes
  have both := hp_incidence w xa yb zt h ct
  exact ⟨C,T,z,h,ct,zt,both.1,both.2,hp_zero w ct⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Equality of two rows is decidable by testing their difference at
    the origin. The disjunction is local to the marked relation. -/
theorem hs_row_cases (w : rw_marked Q e o f M D P) (a b : X) :
    SameRow Q a b ∨ ¬ SameRow Q a b := by
  have g := an_group w
  obtain ⟨x,bx⟩ := g.reversible.onto b a
  have bo := (g.reversible.toProbeSum.zero g.origin b).2
  rcases ro_cases w x with xo|nx
  · exact .inl (g.single ((ag_rows w am_refl xo am_refl).mp bx) bo)
  exact .inr (fun h => nx (g.cancel bx bo h))

/-- If k and l have squares separated by the same difference as k and
    l themselves, their difference vanishes unless k + l is the unit. -/
theorem hs_square_gap (w : rw_marked Q e o f M D P)
    (kk : am_mul Q e o k k q) (ll : am_mul Q e o l l r)
    (lp : IntrinsicSum Q l p k) (rp : IntrinsicSum Q r p q)
    (sum : IntrinsicSum Q l k t) (ne : ¬ SameRow Q e t) : SameRow Q p o := by
  have g := an_group w
  have rk := ad_axis w kk
  have rl := ad_axis w ll
  have rt := an_sum_axis w rl rk sum
  have rp' := az_diff_axis w rl rk lp
  obtain ⟨_,lk,_⟩ := am_total w rl k
  obtain ⟨_,li,_⟩ := am_total w rl p
  obtain ⟨_,kj,_⟩ := am_total w rk p
  obtain ⟨_,tv,_⟩ := am_total w rt p
  have mid := ag_distrib w lp ll li lk
  have last := ag_distrib w lp (aq_comm w lk rk) kj kk
  have eq := g.cancel rp (az_rotate w mid (ad_right w g sum li kj tv) last) am_refl
  exact (ro_cases w p).resolve_right (fun np =>
    ne ((am_cancel w np (am_one_right w rp') (aq_comm w tv rp')).mpr eq))

/-- The factors on opposite faces sum to 2. If both pairs satisfy the
    nontrivial cubic collision equation, the two opposite factors agree. -/
theorem hs_opposite_factors (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (cu : IntrinsicSum Q c u t) (dv : IntrinsicSum Q d v t)
    (cd : am_mul Q e o c d q) (uv : am_mul Q e o u v r)
    (sum : IntrinsicSum Q c d k) (other : IntrinsicSum Q u v l)
    (kk : am_mul Q e o k k q) (ll : am_mul Q e o l l r)
    (rd : Aligned Q e d) (rv : Aligned Q e v) : SameRow Q c v := by
  have g := an_group w
  have rt := an_sum_axis w am_unit am_unit two
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨x,vx⟩ := g.reversible.onto v c
  have ux := az_difference w cu (an_swap w dv) vx
  obtain ⟨p,tx,_⟩ := am_total w rt x
  have xx := ad_right w g two am_one_left am_one_left tx
  have lp := raq_medial w ux vx other xx (an_swap w sum)
  obtain ⟨_,vx',_⟩ := am_total w rv x
  obtain ⟨_,dx,_⟩ := am_total w rd x
  obtain ⟨_,vd,_⟩ := am_total w rv d
  have mid := ag_distrib w ux (aq_comm w uv rv) vx' vd
  have last := ag_distrib w vx (aq_comm w vd rd) dx (aq_comm w cd rd)
  have rp := az_rotate w mid (ad_right w g (an_swap w dv) vx' dx tx) last
  obtain ⟨four,tt⟩ := g.reversible.toProbeSum.total t t
  have lk := raq_medial w (an_swap w cu) (an_swap w dv) other sum tt
  have et : ro_less Q e o e t := ⟨e,ro_unit w,two⟩
  have tf : ro_less Q e o t four := ⟨t,pt,tt⟩
  have po := hs_square_gap w kk ll lp rp lk (ro_strict w (ro_trans w et tf))
  have xo := ((am_zero w tx).mp po).resolve_left pt.2
  exact g.single ((ag_rows w am_refl xo am_refl).mp vx) (g.reversible.toProbeSum.zero g.origin v).2

/-- Compare both shifted cubes. A nonidentical pair must be opposite. -/
theorem hs_joint_opposite (w : rw_marked Q e o f M D P)
    (ai : IntrinsicSum Q a i o) (bj : IntrinsicSum Q b j o)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r)
    (is' : ac_shift Q e o i s) (js : ac_shift Q e o j s)
    (ne : ¬ SameRow Q a b) : IntrinsicSum Q a b o := by
  obtain ⟨c,_,ec,cc,cr⟩ := ar
  obtain ⟨d,_,ed,dd,dr⟩ := br
  obtain ⟨u,_,eu,uu,us⟩ := is'
  obtain ⟨v,_,ev,vv,vs⟩ := js
  have g := an_group w
  have nij : ¬ SameRow Q i j := fun h => ne (an_unique w
    (an_swap w ai) (an_swap w ((ag_rows w am_refl (am_rev h) am_refl).mp bj)))
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  have to' := (g.reversible.toProbeSum.zero g.origin t).2
  have cu := raq_medial w two ai ec eu to'
  have dv := raq_medial w two bj ed ev to'
  obtain ⟨k,sum⟩ := g.reversible.toProbeSum.total c d
  obtain ⟨l,other⟩ := g.reversible.toProbeSum.total u v
  obtain ⟨_,cd,_⟩ := am_total w (ad_axis w cc) d
  obtain ⟨_,uv,_⟩ := am_total w (ad_axis w uu) v
  have kk := hs_equal_cubes w ⟨_,cc,cr⟩ ⟨_,dd,dr⟩ (fun h => ne (g.cancel ec ed h)) am_refl sum cd
  have ll := hs_equal_cubes w ⟨_,uu,us⟩ ⟨_,vv,vs⟩ (fun h => nij (g.cancel eu ev h)) am_refl other uv
  have cv := hs_opposite_factors w two cu dv cd uv sum other kk ll (ad_axis w dd) (ad_axis w vv)
  exact an_swap w ((ag_rows w am_refl (am_rev (g.cancel ec ev cv)) am_refl).mp bj)

/-- At a collision between opposites, (1+a)(1+b) is both 4 and 1+ab. -/
theorem hs_trapped_product (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (ra : Aligned Q e a) (ab : IntrinsicSum Q a b o) (ne : ¬ SameRow Q a b)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r) : am_mul Q e o a b n := by
  obtain ⟨c,_,ec,cc,cr⟩ := ar
  obtain ⟨d,_,ed,dd,dr⟩ := br
  have g := an_group w
  have sum := raq_medial w two ab ec ed (g.reversible.toProbeSum.zero g.origin t).2
  obtain ⟨p,ap,_⟩ := am_total w ra b
  obtain ⟨_,au,_⟩ := am_total w ra d
  obtain ⟨_,cd,_⟩ := am_total w (ad_axis w cc) d
  have tt := hs_equal_cubes w ⟨_,cc,cr⟩ ⟨_,dd,dr⟩ (fun h => ne (g.cancel ec ed h)) am_refl sum cd
  have four := ad_right w g two am_one_left am_one_left tt
  have en := az_rotate w two (an_swap w three) four
  obtain ⟨z,ep⟩ := g.reversible.toProbeSum.total e p
  have du := ad_right w g ec am_one_left au cd
  have pu := an_swap w (ag_distrib w ed (am_one_right w ra) ap au)
  have zo := raq_medial w ed pu ep (an_swap w ab) du
  have eq := g.single (g.reversible.toProbeSum.zero g.origin z).2 zo
  exact am_move w ap am_refl am_refl (g.cancel ep en eq)

/-- This is the complete exceptional case needed for cancellation. -/
theorem hs_shift_ambiguity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) (ra : Aligned Q e a)
    (ai : IntrinsicSum Q a i o) (bj : IntrinsicSum Q b j o)
    (ar : ac_shift Q e o a r) (br : ac_shift Q e o b r)
    (is' : ac_shift Q e o i s) (js : ac_shift Q e o j s) :
    SameRow Q a b ∨ (IntrinsicSum Q a b o ∧ am_mul Q e o a b n) := by
  rcases hs_row_cases w a b with h|ne
  · exact .inl h
  have ab := hs_joint_opposite w ai bj ar br is' js ne
  exact .inr ⟨ab,hs_trapped_product w two three ra ab ne ar br⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- The recovered cone is pointed. A compact homogeneous null vector
    has zero leading coordinate and zero plane component. -/
theorem hs_anisotropic (w : rw_marked Q e o f M D P) :
    hs_pair Q e o true a x a x o ↔ SameRow Q a o ∧ SameRow Q x o := by
  constructor
  · rintro ⟨_,_,_,_,ai,prod,xx,vt,sum⟩
    have pos := ro_transport w (ro_diag w xx) vt
    have z := ro_proper w (rr_norm w ai prod) pos sum
    have ao := ((am_zero w prod).mp z.1).elim id (aq_star_zero w ai).mp
    exact ⟨ao,(ah_anisotropic w xx).mp (am_trans vt z.2)⟩
  rintro ⟨ao,xo⟩
  have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  exact ⟨o,o,o,o,.inl ⟨ao,am_refl⟩,.inl ⟨ao,am_refl⟩,
    ap_compat w (ap_zero w x) (am_rev xo) am_refl am_refl,am_refl,z⟩

theorem hp_compact_null (w : rw_marked Q e o f M D P) (xa : hp_coords Q e o f A x) :
    hs_pair Q e o true A.1 x A.1 x o ↔ hp_same Q A (o,o,o) := by
  obtain ⟨h,_,bf,sum⟩ := xa
  have z := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  have eq := av_same w sum bf h.2.1 z am_zero_left (am_null w)
  exact (hs_anisotropic w).trans
    ⟨fun p => ⟨p.1,eq.mp p.2⟩,fun p => ⟨p.1,eq.mpr p.2⟩⟩

theorem hp_compact_line (w : rw_marked Q e o f M D P) (ha : hp_axes Q e A) (hb : hp_axes Q e B)
    (zt : hp_coords Q e o f T z) (h : hp_wedge Q e o A B C) (ct : hp_correct Q e o true C T) :
    hs_pair Q e o true T.1 z T.1 z o ↔ hp_same Q A (o,o,o) ∨
      ∃ k, am_mul Q e o k A.1 B.1 ∧ am_mul Q e o k A.2.1 B.2.1 ∧
        am_mul Q e o k A.2.2 B.2.2 :=
  (hp_compact_null w zt).trans ((hp_zero w ct).trans (hp_dependence w ha hb h))

theorem hs_boundary (w : rw_marked Q e o f M D P) :
    hs_pair Q e o false e x e y o ↔ ap_value Q e o x y e :=
  (hs_partner_zero w).symm.trans (rball_pole_iff w)

theorem hs_affine_compact (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ q t, hs_read Q e o true e x e y q t :=
  (hs_domain w am_unit am_unit).mpr
    ⟨fun h => am_one_live w ((hs_anisotropic w).mp h).1,
      fun h => am_one_live w ((hs_anisotropic w).mp h).1⟩

theorem hs_affine_ball (w : rw_marked Q e o f M D P)
    (hx : rball Q e o x) (hy : rball Q e o y) :
    ∃ q t, hs_read Q e o false e x e y q t ∧ ¬ SameRow Q t o ∧ ¬ SameRow Q q e := by
  have no {i j : X} (hi : rball Q e o i) (hj : rball Q e o j) :
      ¬ hs_pair Q e o false e i e j o := fun h => rball_avoid w hi hj ((hs_boundary w).mp h)
  obtain ⟨q,t,h⟩ := (hs_domain w am_unit am_unit).mpr ⟨no hx hx,no hy hy⟩
  obtain ⟨_,_,_,inc,one⟩ := hs_laws w h
  exact ⟨q,t,h,fun z => no hx hy (inc.mp z),fun z => no hx hy (one.mp z)⟩

/-- The negative sign really has null vectors. The marked unit is one. -/
theorem hs_null_unit (w : rw_marked Q e o f M D P) :
    hs_pair Q e o false e e e e o ∧ ¬ ∃ q t, hs_read Q e o false e e e e q t := by
  have hit := (hs_boundary w).mpr (ap_scalar w am_unit)
  exact ⟨hit,fun h => ((hs_domain w am_unit am_unit).mp h).1 hit⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

theorem hp_correct_rev (w : rw_marked Q e o f M D P)
    (ct : hp_correct Q e o sign C T) : hp_correct Q e o sign T C := by
  obtain ⟨_,_,ca,di,ej,ib,jc⟩ := ct
  obtain ⟨u,du⟩ := hs_sign_total w sign C.2.1
  obtain ⟨v,ev⟩ := hs_sign_total w sign C.2.2
  exact ⟨u,v,am_star_rev w ca,hs_sign_star w (am_star_rev w di) ib du,
    hs_sign_star w (am_star_rev w ej) jc ev,hs_reverse_sign w du,hs_reverse_sign w ev⟩

theorem hp_epsilon (w : rw_marked Q e o f M D P)
    (el : hs_sign Q o sign e l) (ab : hs_sign Q o sign a b) : am_mul Q e o l a b := by
  cases sign with
  | true => exact am_move w am_one_left el am_refl ab
  | false => exact (an_left w el).mpr ab

theorem hp_minor_star (w : rw_marked Q e o f M D P)
    (h : hp_minor Q e o a b x y r)
    (ai : am_star Q e o a i) (bj : am_star Q e o b j)
    (xu : am_star Q e o x u) (yv : am_star Q e o y v) (rt : am_star Q e o r t) :
    hp_minor Q e o i j u v t := by
  obtain ⟨p,q,ay,bx,sum⟩ := h
  obtain ⟨c,iv,_⟩ := am_total w (am_star_axis w (am_star_rev w ai)) v
  obtain ⟨d,ju,_⟩ := am_total w (am_star_axis w (am_star_rev w bj)) u
  obtain ⟨z,dt⟩ := (an_group w).reversible.toProbeSum.total d t
  have pc := ac_star_product w ai yv ay iv
  have pz := ap_star_add w (ac_star_product w bj xu bx ju) rt sum dt
  exact ⟨c,d,iv,ju,(ag_rows w am_refl am_refl (am_star_congr w pz pc am_refl)).mp dt⟩

theorem hp_columns (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (rj : Aligned Q e j)
    (h : hp_minor Q e o a b x y r) (lk : am_mul Q e o l k m)
    (la : am_mul Q e o l a i) (lx : am_mul Q e o l x u)
    (kb : am_mul Q e o k b j) (ky : am_mul Q e o k y v)
    (mr : am_mul Q e o m r t) : hp_minor Q e o i j u v t :=
  hp_transpose w rj (hp_minor_scale w (hp_transpose w rx h) lk la lx kb ky mr)

/-- The correction J applied to conjugate coordinates acts on the three
    alternating minors by the very same J. The first minor gets two signs. -/
theorem hp_correct_wedge (w : rw_marked Q e o f M D P)
    (au : hp_correct Q e o sign A U) (bv : hp_correct Q e o sign B V)
    (ct : hp_correct Q e o sign C T) (ab : hp_wedge Q e o A B C) :
    hp_wedge Q e o U V T := by
  obtain ⟨_,_,a₀,a₁,a₂,u₁,u₂⟩ := au
  obtain ⟨_,_,b₀,b₁,b₂,v₁,v₂⟩ := bv
  obtain ⟨_,_,c₀,c₁,c₂,t₁,t₂⟩ := ct
  obtain ⟨l,el⟩ := hs_sign_total w sign e
  have ll := hp_epsilon w el (hs_reverse_sign w el)
  have p₁ := hp_epsilon w el u₁
  have p₂ := hp_epsilon w el u₂
  have q₁ := hp_epsilon w el v₁
  have q₂ := hp_epsilon w el v₂
  have axis {a b : X} (h : am_star Q e o a b) := am_star_axis w (am_star_rev w h)
  exact ⟨hp_columns w (axis b₁) (am_closed w p₂ (axis a₂))
      (hp_minor_star w ab.1 a₁ a₂ b₁ b₂ c₀) ll p₁ q₁ p₂ q₂ am_one_left,
    hp_columns w (axis b₂) (axis a₀) (hp_minor_star w ab.2.1 a₂ a₀ b₂ b₀ c₁)
      (am_one_right w (ad_axis w ll)) p₂ q₂ am_one_left am_one_left (hp_epsilon w el t₁),
    hp_columns w (axis b₀) (am_closed w p₁ (axis a₁))
      (hp_minor_star w ab.2.2 a₀ a₁ b₀ b₁ c₂) am_one_left am_one_left am_one_left p₁ q₁
      (hp_epsilon w el t₂)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- The three-term contraction before adjoint and signature correction. -/
def hp_dot (Q : X → X → Prop) (e o : X) (A U : X × X × X) (r : X) :=
  ∃ i j k t, am_mul Q e o A.1 U.1 i ∧ am_mul Q e o A.2.1 U.2.1 j ∧
    am_mul Q e o A.2.2 U.2.2 k ∧ IntrinsicSum Q j k t ∧ IntrinsicSum Q i t r

theorem hp_dot_total (w : rw_marked Q e o f M D P)
    (h : hp_axes Q e A) (U : X × X × X) : ∃ r, hp_dot Q e o A U r := by
  obtain ⟨i,ai,_⟩ := am_total w h.1 U.1
  obtain ⟨j,bj,_⟩ := am_total w h.2.1 U.2.1
  obtain ⟨k,ck,_⟩ := am_total w h.2.2 U.2.2
  obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  obtain ⟨r,it⟩ := (an_group w).reversible.toProbeSum.total i t
  exact ⟨r,i,j,k,t,ai,bj,ck,jk,it⟩

theorem hp_dot_swap (w : rw_marked Q e o f M D P)
    (h : hp_axes Q e U) (d' : hp_dot Q e o A U r) : hp_dot Q e o U A r := by
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := d'
  exact ⟨i,j,k,t,aq_comm w ai h.1,aq_comm w bj h.2.1,aq_comm w ck h.2.2,jk,it⟩

theorem hp_evaluate (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T) (dot : hp_dot Q e o A C r) :
    hs_pair Q e o sign A.1 x T.1 z r := by
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := dot
  exact hp_expansion w xa zt ct ai bj ck jk it

/-- Cauchy-Binet for two rows in three coordinates. Each repeated index
    contributes zero. The six remaining terms pair into three products. -/
theorem hp_binet (w : rw_marked Q e o f M D P)
    (hu : hp_axes Q e U) (hv : hp_axes Q e V)
    (ab : hp_wedge Q e o A B C) (uv : hp_wedge Q e o U V W)
    (au : hp_dot Q e o A U i) (av : hp_dot Q e o A V j)
    (bu : hp_dot Q e o B U k) (bv : hp_dot Q e o B V l)
    (cw : hp_dot Q e o C W r) : hp_minor Q e o i j k l r := by
  obtain ⟨_,_,_,_,a₀,a₁,a₂,a₁₂,ai⟩ := au
  obtain ⟨_,_,_,_,b₀,b₁,b₂,b₁₂,bj⟩ := av
  obtain ⟨_,_,_,_,x₀,x₁,x₂,x₁₂,xk⟩ := bu
  obtain ⟨_,_,_,_,y₀,y₁,y₂,y₁₂,yl⟩ := bv
  obtain ⟨d₀,d₁,d₂,tail,c₀,c₁,c₂,dt,dr⟩ := cw
  have h₀ := hp_minor_self w hu.1 hv.1 a₀ b₀ x₀ y₀
  have h₁ := hp_minor_self w hu.2.1 hv.2.1 a₁ b₁ x₁ y₁
  have h₂ := hp_minor_self w hu.2.2 hv.2.2 a₂ b₂ x₂ y₂
  obtain ⟨m₁₂,m₂₁,h₁₂,h₂₁,s₀⟩ := hp_cross_pair w hv.2.1 hv.2.2 ab.1 uv.1
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ c₀
  obtain ⟨m₂₀,m₀₂,h₂₀,h₀₂,s₁⟩ := hp_cross_pair w hv.2.2 hv.1 ab.2.1 uv.2.1
    a₂ b₂ a₀ b₀ x₂ y₂ x₀ y₀ c₁
  obtain ⟨m₀₁,m₁₀,h₀₁,h₁₀,s₂⟩ := hp_cross_pair w hv.1 hv.2.1 ab.2.2 uv.2.2
    a₀ b₀ a₁ b₁ x₀ y₀ x₁ y₁ c₂
  have g := an_group w
  obtain ⟨r₀,row₀⟩ := g.reversible.toProbeSum.total m₀₁ m₀₂
  obtain ⟨r₁,row₁⟩ := g.reversible.toProbeSum.total m₁₀ m₁₂
  obtain ⟨r₂,row₂⟩ := g.reversible.toProbeSum.total m₂₀ m₂₁
  obtain ⟨v,col⟩ := g.reversible.toProbeSum.total m₁₀ m₂₀
  obtain ⟨z,last⟩ := g.reversible.toProbeSum.total v d₀
  have mid := raq_medial w col s₀ row₁ row₂ last
  have top := raq_medial w s₂ (an_swap w s₁) row₀ col (an_swap w dt)
  have all := az_rotate w top last (an_swap w dr)
  have p₀ := hp_minor_right w h₀ (hp_minor_right w h₀₁ h₀₂ x₁₂ y₁₂ row₀)
    xk yl (g.reversible.toProbeSum.zero g.origin r₀).1
  have p₁ := hp_minor_right w h₁₀
    (hp_minor_right w h₁ h₁₂ x₁₂ y₁₂ (g.reversible.toProbeSum.zero g.origin m₁₂).1) xk yl row₁
  have p₂ := hp_minor_right w h₂₀
    (hp_minor_right w h₂₁ h₂ x₁₂ y₁₂ (g.reversible.toProbeSum.zero g.origin m₂₁).2) xk yl row₂
  exact hp_minor_left w p₀ (hp_minor_left w p₁ p₂ a₁₂ b₁₂ mid) ai bj all

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Two positions have a common output on each of the ordered tables.
    This makes no demand on any other row. -/
def hs_match (K L : X → X → X → Prop) (x y u v : X) :=
  (∃ r, K x y r ∧ K u v r) ∧ (∃ s, L x y s ∧ L u v s)

/-- The inverse extended by zero is involutive. Thus a common reciprocal
    cell gives a common cube even at a pole. -/
theorem hs_match_ambiguity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v b) (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) :
    SameRow Q a b ∨ (IntrinsicSum Q a b o ∧ am_mul Q e o a b n) := by
  obtain ⟨⟨r,⟨_,xx,ar⟩,_,uu,br⟩,_,⟨_,i,s,yy,ai,is',sp⟩,_,j,_,vv,bj,js,jp⟩ := h
  have eq := ac_recip_unique w (hs_inverse_flip w jp) (hs_inverse_flip w sp) am_refl
  exact hs_shift_ambiguity w two three xy.1
    ((ag_rows w (ap_unique w yy xy) am_refl am_refl).mp ai)
    ((ag_rows w (ap_unique w vv uv) am_refl am_refl).mp bj)
    (hs_shift_move w ar (ap_unique w xx xy) am_refl)
    (hs_shift_move w br (ap_unique w uu uv) am_refl) is' (hs_shift_move w js am_refl eq)

/-- A second observation at twice the first argument removes the
    exceptional pair. An exceptional product would be both 3 and 4·3. -/
theorem hs_match_twice (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (xx : IntrinsicSum Q x x z) (uu : IntrinsicSum Q u u p)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) (k' : hs_match (ac_compact Q e o) (ac_partner Q e o) z y p v) :
    ap_value Q e o u v a := by
  have g := an_group w
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨n,three⟩ := g.reversible.toProbeSum.total t e
  have rt := an_sum_axis w am_unit am_unit two
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pn := ro_rise w pt.1 (ro_unit w) three
  obtain ⟨b,uv,_⟩ := ap_total w u v
  rcases hs_match_ambiguity w two three xy uv h with eq|⟨_,ab⟩
  · exact ap_compat w uv am_refl am_refl (am_rev eq)
  obtain ⟨_,ta,_⟩ := am_total w rt a
  obtain ⟨_,tb,_⟩ := am_total w rt b
  have zy := ap_add w xy xy xx (ad_right w g two am_one_left am_one_left ta)
  have pv := ap_add w uv uv uu (ad_right w g two am_one_left am_one_left tb)
  rcases hs_match_ambiguity w two three zy pv k' with eq|⟨_,dbl⟩
  · exact ap_compat w uv am_refl am_refl (am_rev ((am_cancel w pt.2 ta tb).mpr eq))
  obtain ⟨four,tt,_⟩ := am_total w rt t
  have rf := am_closed w tt rt
  obtain ⟨_,fn',_⟩ := am_total w rf n
  have eq := am_congr w dbl (aq_quad w tt ab ta tb fn') am_refl am_refl
  have rn := an_sum_axis w rt am_unit three
  have ef := (am_cancel w pn.2 (am_one_right w rn) (aq_comm w fn' rn)).mpr eq
  have tf : ro_less Q e o t four := ⟨t,pt,ad_right w g two am_one_left am_one_left tt⟩
  have et : ro_less Q e o e t := ⟨e,ro_unit w,two⟩
  exact (ro_strict w (ro_trans w et tf) ef).elim

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- The pole, with all three triples tied to their plane representatives. -/
def hp_polar (Q : X → X → Prop) (e o f : X) (sign : Bool)
    (A : X × X × X) (x : X) (B : X × X × X) (y : X) (T : X × X × X) (p : X) :=
  hp_coords Q e o f A x ∧ hp_coords Q e o f B y ∧ hp_coords Q e o f T p ∧
    ∃ C, hp_wedge Q e o A B C ∧ hp_correct Q e o sign C T

theorem hp_polar_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) :
    ∃ T p, hp_polar Q e o f sign A x B y T p := by
  obtain ⟨C,T,p,ab,ct,tp,_⟩ := hp_construct w sign xa yb
  exact ⟨T,p,xa,yb,tp,C,ab,ct⟩

/-- The only inputs to this determinant are four signed point pairings. -/
def hp_exterior (Q : X → X → Prop) (e o : X) (sign : Bool)
    (a x b y c u d v r : X) :=
  ∃ i j k l, hs_pair Q e o sign a x c u i ∧ hs_pair Q e o sign a x d v j ∧
    hs_pair Q e o sign b y c u k ∧ hs_pair Q e o sign b y d v l ∧ hp_minor Q e o i j k l r

theorem hp_read_dot (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T) (h : hs_pair Q e o sign A.1 x T.1 z r) :
    hp_dot Q e o A C r := by
  obtain ⟨_,dot⟩ := hp_dot_total w xa.1 C
  have eq := hs_unique w (hp_evaluate w xa zt ct dot) h
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := dot
  exact ⟨i,j,k,t,ai,bj,ck,jk,(ag_rows w am_refl am_refl eq).mp it⟩

/-- First argument linear. The determinant gives the pairing with the
    SECOND pole first. No independence or nonnull premise is needed. -/
theorem hp_lagrange_minor (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (af : hs_pair Q e o sign A.1 x F.1 u i) (ag : hs_pair Q e o sign A.1 x G.1 v j)
    (bf : hs_pair Q e o sign B.1 y F.1 u k) (bg : hs_pair Q e o sign B.1 y G.1 v l) :
    hp_minor Q e o i j k l r ↔ hs_pair Q e o sign Z.1 s T.1 p r := by
  obtain ⟨xa,yb,tp,C,ab,ct⟩ := left
  obtain ⟨uf,vg,zs,W,fg,wz⟩ := right
  obtain ⟨U,fu,hu⟩ := hp_correct_total w sign uf.1
  obtain ⟨V,gv,hv⟩ := hp_correct_total w sign vg.1
  have uv := hp_correct_wedge w fu gv wz fg
  have au := hp_read_dot w xa uf (hp_correct_rev w fu) af
  have av := hp_read_dot w xa vg (hp_correct_rev w gv) ag
  have bu := hp_read_dot w yb uf (hp_correct_rev w fu) bf
  have bv := hp_read_dot w yb vg (hp_correct_rev w gv) bg
  have hc := hp_wedge_axes w yb.1 ab
  have det := hp_binet w (r := r) hu hv ab uv au av bu bv
  constructor
  · intro h
    obtain ⟨_,dot⟩ := hp_dot_total w hc Z
    have eq := hp_minor_unique w (hp_binet w hu hv ab uv au av bu bv dot) h
    obtain ⟨i',j',k',t',ai,bj,ck,jk,it⟩ := dot
    have cz : hp_dot Q e o C Z r :=
      ⟨i',j',k',t',ai,bj,ck,jk,(ag_rows w am_refl am_refl eq).mp it⟩
    exact hp_evaluate w zs tp ct (hp_dot_swap w zs.1 cz)
  exact fun h => det (hp_dot_swap w hc (hp_read_dot w zs tp ct h))

theorem hp_lagrange (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s) :
    hp_exterior Q e o sign A.1 x B.1 y F.1 u G.1 v r ↔ hs_pair Q e o sign Z.1 s T.1 p r := by
  constructor
  · rintro ⟨_,_,_,_,af,ag,bf,bg,h⟩
    exact (hp_lagrange_minor w left right af ag bf bg).mp h
  intro h
  obtain ⟨i,af⟩ := hs_total w sign left.1.1.1 right.1.1.1 x u
  obtain ⟨j,ag⟩ := hs_total w sign left.1.1.1 right.2.1.1.1 x v
  obtain ⟨k,bf⟩ := hs_total w sign left.2.1.1.1 right.1.1.1 y u
  obtain ⟨l,bg⟩ := hs_total w sign left.2.1.1.1 right.2.1.1.1 y v
  exact ⟨i,j,k,l,af,ag,bf,bg,(hp_lagrange_minor w left right af ag bf bg).mpr h⟩

theorem hp_norm (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) :
    hp_exterior Q e o sign A.1 x B.1 y A.1 x B.1 y r ↔ hs_pair Q e o sign T.1 p T.1 p r :=
  hp_lagrange w left left

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

theorem hs_match_tables
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : hs_match K L x y u v) : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v := by
  obtain ⟨⟨r,xy,uv⟩,s,yx,vu⟩ := h
  exact ⟨⟨r,(first x y r).mp xy,(first u v r).mp uv⟩,
    s,(second x y s).mp yx,(second u v s).mp vu⟩

theorem hs_match_of_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : ∀ r, K x y r → K u v r) (g : ∀ s, L x y s → L u v s) : hs_match K L x y u v := by
  obtain ⟨⟨r,kr,_⟩,s,ls,_⟩ := ac_total w x y
  have xy := (first x y r).mpr kr
  have yx := (second x y s).mpr ls
  exact ⟨⟨r,xy,h r xy⟩,s,yx,g s yx⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- The normalized determinant calculation uses the four original points
    alone. q is line spread, t is its complementary ratio. -/
def hp_line (Q : X → X → Prop) (e o : X) (sign : Bool)
    (a x b y c u d v q t : X) :=
  ∃ i j k l m n, hp_exterior Q e o sign a x b y a x b y i ∧
    hp_exterior Q e o sign c u d v c u d v j ∧
    hp_exterior Q e o sign a x b y c u d v k ∧
    hp_exterior Q e o sign c u d v a x b y l ∧
    am_mul Q e o i j m ∧ am_mul Q e o k l n ∧ ¬ SameRow Q m o ∧
    hs_div Q e o n m t ∧ IntrinsicSum Q q t e

/-- Polar-line spread is the quadrance between the two poles. -/
theorem hp_line_iff (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s) :
    hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t ↔
      hs_read Q e o sign T.1 p Z.1 s q t := by
  constructor
  · rintro ⟨i,j,k,l,m,n,aa,bb,ab,ba,ij,kl,nm,div,sum⟩
    have tz := (hp_lagrange w right left).mp ba
    exact ⟨i,j,l,k,m,n,(hp_norm w left).mp aa,(hp_norm w right).mp bb,tz,
      (hp_lagrange w left right).mp ab,ij,aq_comm w kl (hs_axis w tz),nm,div,sum⟩
  rintro ⟨i,j,k,l,m,n,tt,zz,tz,zt,ij,kl,nm,div,sum⟩
  exact ⟨i,j,l,k,m,n,(hp_norm w left).mpr tt,(hp_norm w right).mpr zz,
    (hp_lagrange w left right).mpr zt,(hp_lagrange w right left).mpr tz,
    ij,aq_comm w kl (hs_axis w zt),nm,div,sum⟩

theorem hp_line_domain (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s) :
    (∃ q t, hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t) ↔
      (¬ hp_exterior Q e o sign A.1 x B.1 y A.1 x B.1 y o) ∧
      (¬ hp_exterior Q e o sign F.1 u G.1 v F.1 u G.1 v o) := by
  have dom := hs_domain w (sign := sign) (x := p) (y := s)
    left.2.2.1.1.1 right.2.2.1.1.1
  constructor
  · rintro ⟨q,t,h⟩
    obtain ⟨nt,nz⟩ := dom.mp ⟨q,t,(hp_line_iff w left right).mp h⟩
    exact ⟨fun a' => nt ((hp_norm w left).mp a'),fun b' => nz ((hp_norm w right).mp b')⟩
  rintro ⟨na,nb⟩
  obtain ⟨q,t,h⟩ := dom.mpr ⟨fun a' => na ((hp_norm w left).mpr a'),
    fun b' => nb ((hp_norm w right).mpr b')⟩
  exact ⟨q,t,(hp_line_iff w left right).mpr h⟩

/-- Eliminate both pole witnesses from the domain test. -/
theorem hp_domain_points (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (x y u v : X) :
    (∃ q t, hp_line Q e o sign a x b y c u d v q t) ↔
      (¬ hp_exterior Q e o sign a x b y a x b y o) ∧
      (¬ hp_exterior Q e o sign c u d v c u d v o) := by
  obtain ⟨_,_,xa⟩ := hp_resolve w ra x
  obtain ⟨_,_,yb⟩ := hp_resolve w rb y
  obtain ⟨_,_,uc⟩ := hp_resolve w rc u
  obtain ⟨_,_,vd⟩ := hp_resolve w rd v
  obtain ⟨_,_,left⟩ := hp_polar_total w sign xa yb
  obtain ⟨_,_,right⟩ := hp_polar_total w sign uc vd
  exact hp_line_domain w left right

theorem hp_compact_gram (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) :
    hp_exterior Q e o true A.1 x B.1 y A.1 x B.1 y o ↔ hp_same Q A (o,o,o) ∨
      ∃ k, am_mul Q e o k A.1 B.1 ∧ am_mul Q e o k A.2.1 B.2.1 ∧
        am_mul Q e o k A.2.2 B.2.2 := by
  obtain ⟨T,p,left⟩ := hp_polar_total w true xa yb
  have eq := hp_norm w (r := o) left
  obtain ⟨_,_,tp,_,ab,ct⟩ := left
  exact eq.trans (hp_compact_line w xa.1 yb.1 tp ab ct)

/-- The independent pair (1,1,0), (0,0,1) spans a line with null pole on
    the negative face. The same inputs have a compact reading. -/
theorem hp_boundary_line (w : rw_marked Q e o f M D P) :
    hp_polar Q e o f false (e,e,o) e (o,o,e) f (e,e,o) e ∧
    ¬ hp_same Q (e,e,o) (o,o,o) ∧
    hp_exterior Q e o false e e o f e e o f o ∧
    (¬ ∃ q t, hp_line Q e o false e e o f e e o f q t) ∧
    ∃ q t, hp_line Q e o true e e o f e e o f q t := by
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  have zero := g.reversible.toProbeSum.zero g.origin
  have xa : hp_coords Q e o f (e,e,o) e :=
    ⟨⟨am_unit,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have yb : hp_coords Q e o f (o,o,e) f :=
    ⟨⟨am_null w,am_null w,am_unit⟩,f,am_one_left,(zero f).1⟩
  have ab : hp_wedge Q e o (e,e,o) (o,o,e) (e,n,o) :=
    ⟨⟨e,o,am_one_left,am_zero_left,(zero e).1⟩,⟨o,e,am_zero_left,am_one_left,en⟩,
      ⟨o,o,am_one_left,am_one_left,(zero o).1⟩⟩
  have ct : hp_correct Q e o false (e,n,o) (e,e,o) :=
    ⟨n,o,am_star_one,an_self w en,am_star_zero,an_swap w en,(zero o).1⟩
  have left : hp_polar Q e o f false (e,e,o) e (o,o,e) f (e,e,o) e :=
    ⟨xa,yb,xa,(e,n,o),ab,ct⟩
  have hit := (hp_norm w left).mpr (hs_null_unit w).1
  have pos : ¬ hp_exterior Q e o true e e o f e e o f o := by
    intro h
    have dep := (hp_compact_gram w xa yb).mp h
    exact am_one_live w ((hp_dependence w xa.1 yb.1 ab).mpr dep).1
  exact ⟨left,fun z' => am_one_live w z'.1,hit,
    fun h => ((hp_line_domain w left left).mp h).1 hit,
    (hp_domain_points w true am_unit (am_null w) am_unit (am_null w) e f e f).mpr ⟨pos,pos⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- A row of K that always admits the same output singles out the
    unit row of output names. It need not single out one name. -/
def hs_unit (K : X → X → X → Prop) (i : X) := ∃ u, ConstantRow K u i

theorem hs_unit_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) :
    hs_unit K i ↔ SameRow Q e i := by
  constructor
  · rintro ⟨u,h⟩
    exact ac_compact_unique w (ac_unit w (ap_null w (ra_origin w) u)).1 ((first u o i).mp (h o))
  intro ei
  refine ⟨o,?_⟩
  intro x
  obtain ⟨a,p,s⟩ := (ac_unit w (ap_zero w x)).1
  exact (first o x i).mpr ⟨a,p,hs_shift_move w s am_refl ei⟩

theorem hs_scalar_named (w : rw_marked Q e o f M D P) (ei : SameRow Q e i)
    (ra : Aligned Q e a) : ap_value Q e o a i a :=
  ap_compat w (ap_scalar w ra) am_refl ei am_refl

/-- The comparison uses only the two tables, a mark, and the incidence
    relation read from one of the tables. It does not name an origin,
    pairing, product, adjoint, frame, or choice of cube root. -/
def hs_decode (R : X → X → Prop) (e : X) (K L : X → X → X → Prop) (x y a : X) :=
  Aligned R e a ∧ hs_match K L x y a e ∧
    ∃ z b, IntrinsicSum R x x z ∧ IntrinsicSum R a a b ∧ hs_match K L z y b e

theorem hs_value_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : ap_value Q e o x y a) (uv : ap_value Q e o u v a) : hs_match K L x y u v := by
  apply hs_match_of_cells w first second
  · intro r h
    obtain ⟨_,v',s⟩ := (first x y r).mp h
    exact (first u v r).mpr ⟨a,uv,hs_shift_move w s (ap_unique w v' xy) am_refl⟩
  intro r h
  obtain ⟨_,b,c,v',neg,s,inv⟩ := (second x y r).mp h
  exact (second u v r).mpr ⟨a,b,c,uv,
    (ag_rows w (ap_unique w v' xy) am_refl am_refl).mp neg,s,inv⟩

theorem hs_decode_pair (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ei : SameRow Q e i) : ap_value Q e o x y a ↔ hs_decode Q i K L x y a := by
  have axis := ir_aligned (dc_rows w.1) ei (am_refl (Q := Q) (x := a))
  constructor
  · intro xy
    have g := an_group w
    obtain ⟨z,xz⟩ := g.reversible.toProbeSum.total x x
    obtain ⟨b,ab⟩ := g.reversible.toProbeSum.total a a
    have ae := hs_scalar_named w ei xy.1
    have be := hs_scalar_named w ei (an_sum_axis w xy.1 xy.1 ab)
    exact ⟨axis.mp xy.1,hs_value_cells w first second xy ae,z,b,xz,ab,
      hs_value_cells w first second (ap_add w xy xy xz ab) be⟩
  rintro ⟨ra,h,z,b,xz,ab,k'⟩
  obtain ⟨_,xy,_⟩ := ap_total w x y
  have ae := hs_match_twice w xy xz ab (hs_match_tables first second h)
    (hs_match_tables first second k')
  exact ap_compat w xy am_refl am_refl (ap_unique w ae (hs_scalar_named w ei (axis.mpr ra)))

theorem hs_decode_move (d : Equivalent Q R) :
    hs_decode Q e K L x y a ↔ hs_decode R e K L x y a := by
  have axis := aligned_change d e a
  constructor
  · rintro ⟨ra,h,z,b,xz,ab,t⟩
    exact ⟨axis.mp ra,h,z,b,(d.sum _ _ _).mp xz,(d.sum _ _ _).mp ab,t⟩
  rintro ⟨ra,h,z,b,xz,ab,t⟩
  exact ⟨axis.mpr ra,h,z,b,(d.sum _ _ _).mpr xz,(d.sum _ _ _).mpr ab,t⟩

theorem hs_decode_flip (w : rw_marked Q e o f M D P) :
    hs_decode (po_flip Q o) i K L x y a ↔ hs_decode Q i K L x y a := by
  have axis : Aligned (po_flip Q o) i a ↔ Aligned Q i a := mi_align w.1 (an_map w).1
  have add := (an_flip w).2.2.1
  constructor
  · rintro ⟨ra,h,z,b,xz,ab,t⟩
    exact ⟨axis.mp ra,h,z,b,(add _ _ _).mp xz,(add _ _ _).mp ab,t⟩
  rintro ⟨ra,h,z,b,xz,ab,t⟩
  exact ⟨axis.mpr ra,h,z,b,(add _ _ _).mpr xz,(add _ _ _).mpr ab,t⟩

/-- Both faces give the very same graph on names, including at the
    zero-extended pole. Neither face needs a polarity tag. -/
theorem hs_decode_faces (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    (ap_value Q e o x y a ↔ hs_decode (Links K) i K L x y a) ∧
    (ap_value Q e o x y a ↔ hs_decode (Links L) i K L x y a) := by
  have h := hs_decode_pair (x := x) (y := y) (a := a) w first second ((hs_unit_iff w first).mp ui)
  have g := h.trans (hs_decode_flip w).symm
  rcases au_pair w first second with ⟨d,t⟩|⟨d,t⟩
  · exact ⟨h.trans (hs_decode_move d),g.trans (hs_decode_move t)⟩
  exact ⟨g.trans (hs_decode_move t),h.trans (hs_decode_move d)⟩

/-- Equality of all pairing propositions, with no identification of
    either unit name, origin, second axis or contact relation required. -/
theorem hs_decode_unique {M' D' P' : X → X → Prop} {e' o' f' : X}
    (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (first' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (second' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    ap_value Q e o x y a ↔ ap_value R e' o' x y a := by
  have ue := (hs_unit_iff w first).mpr am_refl
  exact (hs_decode_faces w first second ue).1.trans (hs_decode_faces w' first' second' ue).1.symm

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Read the conjugate of an axis value from the reversed entry. -/
theorem hs_pair_star (w : rw_marked Q e o f M D P) (ei : SameRow Q e i) :
    am_star Q e o a b ↔ ap_value Q e o a i a ∧ ap_value Q e o i a b := by
  constructor
  · intro ab
    have ae := hs_scalar_named w ei (am_star_axis w ab)
    exact ⟨ae,ap_swap w ae ab⟩
  exact fun h => ah_symmetric w h.1 h.2

theorem hs_pair_product (w : rw_marked Q e o f M D P)
    (bd : am_star Q e o b d) (ab : am_mul Q e o a b c) : ap_value Q e o a d c :=
  ah_right w (ap_scalar w (ad_axis w ab)) (am_star_rev w bd)
    (am_one_right w (am_star_axis w (am_star_rev w bd))) ab

/-- Reconstruct the action on a point by testing against every direction.
    The agreement test in the converse only needs the two candidate images. -/
theorem hs_pair_action (w : rw_marked Q e o f M D P)
    (ei : SameRow Q e i) {H : X → X → X → Prop} (read : ∀ x y a, ap_value Q e o x y a ↔ H x y a) :
    am_mul Q e o a x y ↔ H a i a ∧
      ∀ t, ∃ b d c, H x t b ∧ H i b d ∧ H a d c ∧ H y t c := by
  constructor
  · intro xy
    have ra := ad_axis w xy
    refine ⟨(read _ _ _).mp (hs_scalar_named w ei ra),?_⟩
    intro t
    obtain ⟨b,xt,_⟩ := ap_total w x t
    obtain ⟨d,_,bd,_⟩ := am_star_total w xt.1
    obtain ⟨c,ab,_⟩ := am_total w ra b
    exact ⟨b,d,c,(read _ _ _).mp xt,(read _ _ _).mp ((hs_pair_star w ei).mp bd).2,
      (read _ _ _).mp (hs_pair_product w bd ab),(read _ _ _).mp (ap_linear w xt xy ab)⟩
  rintro ⟨ae,h⟩
  have ra := ((read _ _ _).mpr ae).1
  obtain ⟨u,xu,_⟩ := am_total w ra x
  have agree (t : X) : ∃ c, ap_value Q e o u t c ∧ ap_value Q e o y t c := by
    obtain ⟨b,d,c,xt,eb,ad,yt⟩ := h t
    have p := (read _ _ _).mpr xt
    have bd := ah_symmetric w (hs_scalar_named w ei p.1) ((read _ _ _).mpr eb)
    obtain ⟨_,ab,_⟩ := am_total w ra b
    have eq := ap_unique w (hs_pair_product w bd ab) ((read _ _ _).mpr ad)
    exact ⟨c,ap_linear w p xu (am_move w ab am_refl am_refl eq),(read _ _ _).mpr yt⟩
  obtain ⟨_,uu,yu⟩ := agree u
  obtain ⟨_,uy,yy⟩ := agree y
  exact am_move w xu am_refl am_refl (hs_probe_identify w uu yu uy yy)

/-- Addition can be read on either incidence relation. -/
theorem hs_sums_faces (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (IntrinsicSum Q x y z ↔ IntrinsicSum (Links K) x y z) ∧
    (IntrinsicSum Q x y z ↔ IntrinsicSum (Links L) x y z) := by
  have back := ((an_flip w).2.2.1 x y z).symm
  rcases au_pair w first second with ⟨d,t⟩|⟨d,t⟩
  · exact ⟨d.sum x y z,back.trans (t.sum x y z)⟩
  exact ⟨back.trans (t.sum x y z),d.sum x y z⟩

theorem hs_decoded_star (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    am_star Q e o a b ↔ hs_decode (Links K) i K L a i a ∧ hs_decode (Links K) i K L i a b := by
  have left := (hs_decode_faces (x := a) (y := i) (a := a) w first second ui).1
  have right := (hs_decode_faces (x := i) (y := a) (a := b) w first second ui).1
  exact (hs_pair_star w ((hs_unit_iff w first).mp ui)).trans
    ⟨fun h => ⟨left.mp h.1,right.mp h.2⟩,fun h => ⟨left.mpr h.1,right.mpr h.2⟩⟩

theorem hs_decoded_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ui : hs_unit K i) :
    am_mul Q e o a x y ↔ hs_decode (Links K) i K L a i a ∧
      ∀ t, ∃ b d c, hs_decode (Links K) i K L x t b ∧ hs_decode (Links K) i K L i b d ∧
        hs_decode (Links K) i K L a d c ∧ hs_decode (Links K) i K L y t c :=
  hs_pair_action w ((hs_unit_iff w first).mp ui) (H := hs_decode (Links K) i K L) (fun _ _ _ => (hs_decode_faces w first second ui).1)

/-- The same two tables give the same arithmetic graphs even
    across different presentations of the input geometry. -/
theorem hs_arithmetic_unique {M' D' P' : X → X → Prop} {e' o' f' : X}
    (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (first' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (second' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    SameRow Q e e' ∧ SameRow Q o o' ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ a b, am_star Q e o a b ↔ am_star R e' o' a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ am_mul R e' o' a x y) ∧
    (∀ x y a, ap_value Q e o x y a ↔ ap_value R e' o' x y a) := by
  have unit := (hs_unit_iff w' first').mpr am_refl
  have sums (x y z : X) : IntrinsicSum Q x y z ↔ IntrinsicSum R x y z :=
    (hs_sums_faces w first second).1.trans (hs_sums_faces w' first' second').1.symm
  have g := an_group w
  have idem := (sums o' o' o').mpr (((an_group w').reversible.toProbeSum.zero (ra_origin w') o').2)
  have oo := g.cancel (g.reversible.toProbeSum.zero g.origin o').2 idem am_refl
  exact ⟨(hs_unit_iff w first).mp unit,oo,sums,
   fun _ _ => (hs_decoded_star w first second unit).trans (hs_decoded_star w' first' second' unit).symm,
   fun _ _ _ => (hs_decoded_action w first second unit).trans (hs_decoded_action w' first' second' unit).symm,
   fun _ _ _ => hs_decode_unique w first second w' first' second'⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

theorem hs_zero_translate (w : rw_marked Q e o f M D P) :
    SameRow Q x y ↔ IntrinsicSum Q x o y := by
  have g := an_group w
  have z := (g.reversible.toProbeSum.zero g.origin x).2
  exact ⟨fun h => (ag_rows w am_refl am_refl h).mp z,g.single z⟩

/-- Identical tables suffice even if both presentations use different
    names for zero and one. Ratios agree as relations, so the domain test
    and the excluded cases are also independent of the presentation. -/
theorem hs_comparison_unique {M' D' P' : X → X → Prop} {e' o' f' : X}
    (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (w' : rw_marked R e' o' f' M' D' P')
    (first' : ∀ x y z, K x y z ↔ ac_compact R e' o' x y z)
    (second' : ∀ x y z, L x y z ↔ ac_partner R e' o' x y z) :
    SameRow Q e e' ∧ SameRow Q o o' ∧
    (∀ x y z, IntrinsicSum Q x y z ↔ IntrinsicSum R x y z) ∧
    (∀ a b, am_star Q e o a b ↔ am_star R e' o' a b) ∧
    (∀ a x y, am_mul Q e o a x y ↔ am_mul R e' o' a x y) ∧
    (∀ x y a, ap_value Q e o x y a ↔ ap_value R e' o' x y a) ∧
    (∀ x y, SameRow Q x y ↔ SameRow R x y) ∧
    (∀ a b, ac_recip Q e o a b ↔ ac_recip R e' o' a b) ∧
    (∀ sign a x b y r, hs_pair Q e o sign a x b y r ↔ hs_pair R e' o' sign a x b y r) ∧
    (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R e' o' sign a x b y q t) := by
  obtain ⟨ee,oo,add,star,mul,pair⟩ := hs_arithmetic_unique w first second w' first' second'
  have rows (x y : X) : SameRow Q x y ↔ SameRow R x y :=
    (hs_zero_translate w).trans ((ag_rows w am_refl oo am_refl).trans
      ((add x o' y).trans (hs_zero_translate w').symm))
  have null (x : X) : SameRow Q x o ↔ SameRow R x o' :=
    Iff.trans ⟨fun h => am_trans h oo,fun h => am_trans h (am_rev oo)⟩ (rows x o')
  have unit (a b : X) : am_mul Q e o a b e ↔ am_mul R e' o' a b e' :=
    Iff.trans ⟨fun h => am_move w h am_refl am_refl ee,
      fun h => am_move w h am_refl am_refl (am_rev ee)⟩ (mul a b e')
  have inv (a b : X) : ac_recip Q e o a b ↔ ac_recip R e' o' a b := by
    constructor
    · rintro (⟨h,k⟩|m)
      · exact .inl ⟨(null a).mp h,(null b).mp k⟩
      exact .inr ((unit a b).mp m)
    rintro (⟨h,k⟩|m)
    · exact .inl ⟨(null a).mpr h,(null b).mpr k⟩
    exact .inr ((unit a b).mpr m)
  have div (a b t : X) : hs_div Q e o a b t ↔ hs_div R e' o' a b t := by
    constructor
    · rintro ⟨i,h,g⟩
      exact ⟨i,(inv b i).mp h,(mul a i t).mp g⟩
    rintro ⟨i,h,g⟩
    exact ⟨i,(inv b i).mpr h,(mul a i t).mpr g⟩
  have signed (s : Bool) (x y : X) : hs_sign Q o s x y ↔ hs_sign R o' s x y := by
    cases s with
    | true => exact rows x y
    | false => exact (ag_rows w am_refl am_refl oo).trans (add x y o')
  have form (s : Bool) (a x b y r : X) :
      hs_pair Q e o s a x b y r ↔ hs_pair R e' o' s a x b y r := by
    constructor
    · rintro ⟨i,u,v,t,bi,ai,xy,vt,ut⟩
      exact ⟨i,u,v,t,(star b i).mp bi,(mul a i u).mp ai,(pair x y v).mp xy,
        (signed s v t).mp vt,(add u t r).mp ut⟩
    rintro ⟨i,u,v,t,bi,ai,xy,vt,ut⟩
    exact ⟨i,u,v,t,(star b i).mpr bi,(mul a i u).mpr ai,(pair x y v).mpr xy,
      (signed s v t).mpr vt,(add u t r).mpr ut⟩
  refine ⟨ee,oo,add,star,mul,pair,rows,inv,form,?_⟩
  intro s a x b y q t
  have balance := (ag_rows w (x := q) (y := t) am_refl am_refl ee).trans (add q t e')
  constructor
  · rintro ⟨i,j,c,d,r,p,xx,yy,xy,yx,ij,cd,nr,h,k⟩
    exact ⟨i,j,c,d,r,p,(form s a x a x i).mp xx,(form s b y b y j).mp yy,
      (form s a x b y c).mp xy,(form s b y a x d).mp yx,(mul i j r).mp ij,(mul c d p).mp cd,
      fun z => nr ((null r).mpr z),(div p r t).mp h,balance.mp k⟩
  rintro ⟨i,j,c,d,r,p,xx,yy,xy,yx,ij,cd,nr,h,k⟩
  exact ⟨i,j,c,d,r,p,(form s a x a x i).mpr xx,(form s b y b y j).mpr yy,
    (form s a x b y c).mpr xy,(form s b y a x d).mpr yx,(mul i j r).mpr ij,(mul c d p).mpr cd,
    fun z => nr ((null r).mp z),(div p r t).mpr h,balance.mpr k⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {sign : Bool}

/-- The axis test upgrades both normalized outputs to literal points.
    It does not identify arbitrary points of the ambient plane. -/
theorem hs_exact_read_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : hs_read Q e o sign a x b y q t) :
    ∀ i j, hs_read Q e o sign a x b y i j ↔ i = q ∧ j = t := by
  obtain ⟨_,sq,st,_⟩ := hs_laws w h
  intro i j
  constructor
  · intro g
    obtain ⟨r,s⟩ := hs_read_unique w g h
    exact ⟨pin (rw_exact pin (am_star_axis w sq)) r,
      pin (rw_exact pin (am_star_axis w st)) s⟩
  rintro ⟨iq,jt⟩
  subst i
  subst j
  exact h

/-- The two diagonal tests are necessary and sufficient. The
    complementary readings are self-adjoint and detect incidence. -/
theorem hs_exact_point_test (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sign : Bool) (ra : Aligned Q e a) (rb : Aligned Q e b) (x y : X) :
    ((¬ hs_pair Q e o sign a x a x o) ∧ (¬ hs_pair Q e o sign b y b y o)) ↔
      ∃ q t, (∀ i j, hs_read Q e o sign a x b y i j ↔ i = q ∧ j = t) ∧
        IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
        (t = o ↔ hs_pair Q e o sign a x b y o) ∧
        (q = e ↔ hs_pair Q e o sign a x b y o) := by
  refine (hs_domain w ra rb).symm.trans ?_
  constructor
  · rintro ⟨q,t,h⟩
    obtain ⟨sum,sq,st,inc,unit⟩ := hs_laws w h
    have zero : t = o ↔ SameRow Q t o := by
      refine ⟨?_,fun r => pin (rw_exact pin (am_null w)) r⟩
      rintro rfl
      exact am_refl
    have one : q = e ↔ SameRow Q q e := by
      refine ⟨?_,fun r => pin (.inl rfl) r⟩
      rintro rfl
      exact am_refl
    exact ⟨q,t,hs_exact_read_unique w pin h,sum,sq,st,zero.trans inc,one.trans unit⟩
  rintro ⟨q,t,only,_⟩
  exact ⟨q,t,(only q t).mpr ⟨rfl,rfl⟩⟩

/-- The line test uses the original point pairs. Pole witnesses
    are constructed before reducing the result to point quadrance. -/
theorem hs_exact_line_test (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sign : Bool) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (rc : Aligned Q e c) (rd : Aligned Q e d) (x y u v : X) :
    ((¬ hp_exterior Q e o sign a x b y a x b y o) ∧
      (¬ hp_exterior Q e o sign c u d v c u d v o)) ↔
      ∃ q t, (∀ i j, hp_line Q e o sign a x b y c u d v i j ↔ i = q ∧ j = t) ∧
        IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t := by
  refine (hp_domain_points w sign ra rb rc rd x y u v).symm.trans ?_
  constructor
  · rintro ⟨q,t,h⟩
    obtain ⟨_,_,xa⟩ := hp_resolve w ra x
    obtain ⟨_,_,yb⟩ := hp_resolve w rb y
    obtain ⟨_,_,uc⟩ := hp_resolve w rc u
    obtain ⟨_,_,vd⟩ := hp_resolve w rd v
    obtain ⟨_,_,left⟩ := hp_polar_total w sign xa yb
    obtain ⟨_,_,right⟩ := hp_polar_total w sign uc vd
    have read := (hp_line_iff w left right).mp h
    obtain ⟨sum,sq,st,_⟩ := hs_laws w read
    exact ⟨q,t,fun i j => (hp_line_iff w left right).trans
      (hs_exact_read_unique w pin read i j),sum,sq,st⟩
  rintro ⟨q,t,only,_⟩
  exact ⟨q,t,(only q t).mpr ⟨rfl,rfl⟩⟩

/-- An arbitrary second presentation of these tables must use the
    original unit and origin. Every signed measurement graph agrees
    pointwise, including the cases with no normalized reading. -/
theorem hs_exact_metric_return (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : rax_solution R i K L) :
    i = e ∧ Origin R o ∧
    (∀ sign a x b y r, hs_pair Q e o sign a x b y r ↔ hs_pair R i o sign a x b y r) ∧
    (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R i o sign a x b y q t) ∧
    (∀ sign a x b y c u d v q t,
      hp_line Q e o sign a x b y c u d v q t ↔ hp_line R i o sign a x b y c u d v q t) := by
  obtain ⟨j,_,_,_,_,g,p,r⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨ei,oj,add,_,mul,_,rows,inv,pair,read⟩ := hs_comparison_unique w k l g p r
  have ie := pin (.inl rfl) (am_rev ei)
  have jo := pin (rw_exact pin (am_null w)) (am_rev oj)
  subst i
  subst j
  have exterior (sign : Bool) (a x b y c u d v z : X) :
      hp_exterior Q e o sign a x b y c u d v z ↔
      hp_exterior R e o sign a x b y c u d v z := by
    constructor
    · rintro ⟨i,j,k,l,ac,ad,bc,bd,m,n,il,jk,s⟩
      exact ⟨i,j,k,l,(pair sign a x c u i).mp ac,(pair sign a x d v j).mp ad,
        (pair sign b y c u k).mp bc,(pair sign b y d v l).mp bd,
        m,n,(mul i l m).mp il,(mul j k n).mp jk,(add n z m).mp s⟩
    rintro ⟨i,j,k,l,ac,ad,bc,bd,m,n,il,jk,s⟩
    exact ⟨i,j,k,l,(pair sign a x c u i).mpr ac,(pair sign a x d v j).mpr ad,
      (pair sign b y c u k).mpr bc,(pair sign b y d v l).mpr bd,
      m,n,(mul i l m).mpr il,(mul j k n).mpr jk,(add n z m).mpr s⟩
  refine ⟨rfl,ra_origin g,pair,read,?_⟩
  intro sign a x b y c u d v q t
  have aa := exterior sign a x b y a x b y
  have bb := exterior sign c u d v c u d v
  have ab := exterior sign a x b y c u d v
  have ba := exterior sign c u d v a x b y
  constructor
  · rintro ⟨i,j,k,l,m,n,h,g,p,r,ij,kl,live,⟨z,mz,nz⟩,sum⟩
    exact ⟨i,j,k,l,m,n,(aa i).mp h,(bb j).mp g,(ab k).mp p,(ba l).mp r,
      (mul i j m).mp ij,(mul k l n).mp kl,fun a => live ((rows m o).mpr a),
      ⟨z,(inv m z).mp mz,(mul n z t).mp nz⟩,(add q t e).mp sum⟩
  rintro ⟨i,j,k,l,m,n,h,g,p,r,ij,kl,live,⟨z,mz,nz⟩,sum⟩
  exact ⟨i,j,k,l,m,n,(aa i).mpr h,(bb j).mpr g,(ab k).mpr p,(ba l).mpr r,
    (mul i j m).mpr ij,(mul k l n).mpr kl,fun a => live ((rows m o).mp a),
    ⟨z,(inv m z).mpr mz,(mul n z t).mpr nz⟩,(add q t e).mpr sum⟩

/-- Contractions and the returned reciprocal table identify the
    largest region free of poles. There the actual reciprocal works
    in both orders. The blank convention is unnecessary there. -/
theorem hs_exact_region (w : rw_marked Q e o f M D P)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    rball_closed Q e o (rball Q e o) ∧
    (∀ x y, rball Q e o x → rball Q e o y → ¬ L x y o) ∧
    (∀ S : X → Prop, rball_closed Q e o S →
      (∀ x y, S x → S y → ¬ L x y o) → ∀ x, S x → rball Q e o x) ∧
    ∀ x y z, rball Q e o x → rball Q e o y → L x y z →
      ∃ a b c, ap_value Q e o x y a ∧ IntrinsicSum Q a b o ∧ ac_shift Q e o b c ∧
        am_mul Q e o c z e ∧ am_mul Q e o z c e := by
  have pole (x y : X) := (l x y o).trans (rball_pole_iff w)
  refine ⟨rball_contract w,fun x y hx hy h => rball_avoid w hx hy ((pole x y).mp h),?_,?_⟩
  · intro S closed safe x hx
    exact rball_greatest w closed
      (fun {i j} hi hj a => safe i j hi hj ((pole i j).mpr a)) hx
  intro x y z hx hy h
  exact ((rball_regular w hx hy).2 z ((l x y z).mp h)).2

/-- One input supplies both graphs, the domain tests, and the common
    unit for every presentation of those two graphs. -/
theorem hs_exact_geometry (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
    (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
    (∀ a x, hs_pair Q e o true a x a x o ↔ a = o ∧ x = o) ∧
    (∀ x y, ∃ q t, hs_read Q e o true e x e y q t) ∧
    (∀ x y, rball Q e o x → rball Q e o y → ∃ q t, hs_read Q e o false e x e y q t) ∧
    (¬ ∃ q t, hs_read Q e o false e e e e q t) ∧
    (¬ ∃ q t, hp_line Q e o false e e o f e e o f q t) ∧
    (∃ q t, hp_line Q e o true e e o f e e o f q t) ∧
    rball Q e o o ∧ (∃ x, rball Q e o x ∧ x ≠ o) ∧ ¬ rball Q e o e ∧
    (∀ sign a b, Aligned Q e a → Aligned Q e b → ∀ x y,
    ((¬ hs_pair Q e o sign a x a x o) ∧ (¬ hs_pair Q e o sign b y b y o)) ↔
      ∃ q t, (∀ i j, hs_read Q e o sign a x b y i j ↔ i = q ∧ j = t) ∧
        IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
        (t = o ↔ hs_pair Q e o sign a x b y o) ∧
        (q = e ↔ hs_pair Q e o sign a x b y o)) ∧
    (∀ sign a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
      ∀ x y u v,
    ((¬ hp_exterior Q e o sign a x b y a x b y o) ∧
      (¬ hp_exterior Q e o sign c u d v c u d v o)) ↔
      ∃ q t, (∀ i j, hp_line Q e o sign a x b y c u d v i j ↔ i = q ∧ j = t) ∧
        IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t) ∧
    (rball_closed Q e o (rball Q e o) ∧
    (∀ x y, rball Q e o x → rball Q e o y → ¬ L x y o) ∧
    (∀ S : X → Prop, rball_closed Q e o S →
      (∀ x y, S x → S y → ¬ L x y o) → ∀ x, S x → rball Q e o x) ∧
    ∀ x y z, rball Q e o x → rball Q e o y → L x y z →
      ∃ a b c, ap_value Q e o x y a ∧ IntrinsicSum Q a b o ∧ ac_shift Q e o b c ∧
        am_mul Q e o c z e ∧ am_mul Q e o z c e) ∧
    ∀ R i, rax_solution R i K L →
    i = e ∧ Origin R o ∧
    (∀ sign a x b y r, hs_pair Q e o sign a x b y r ↔ hs_pair R i o sign a x b y r) ∧
    (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R i o sign a x b y q t) ∧
    (∀ sign a x b y c u d v q t,
      hp_line Q e o sign a x b y c u d v q t ↔ hp_line R i o sign a x b y c u d v q t) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,_,_,miss,hit⟩ := hp_boundary_line w
  obtain ⟨v,inside,live⟩ := rball_nonzero w
  have row (a : X) : SameRow Q a o ↔ a = o := by
    refine ⟨fun r => pin (rw_exact pin (am_null w)) r,?_⟩
    rintro rfl
    exact am_refl
  refine ⟨e,o,f,K,L,s,pin,ra_origin w,k,l,?_,hs_affine_compact w,?_,(hs_null_unit w).2,
    miss,hit,rball_origin w,⟨v,inside,fun eq => live ((row v).mpr eq)⟩,
    fun he => rball_avoid w he he (ap_scalar w am_unit),
    fun sign _ _ => hs_exact_point_test w pin sign,
    fun sign _ _ _ _ => hs_exact_line_test w pin sign,hs_exact_region w l,
    fun _ _ => hs_exact_metric_return w pin k l⟩
  · intro a x
    exact (hs_anisotropic w).trans
      ⟨fun p => ⟨(row a).mp p.1,(row x).mp p.2⟩,
       fun p => ⟨(row a).mpr p.1,(row x).mpr p.2⟩⟩
  intro x y hx hy
  obtain ⟨q,t,r,_⟩ := hs_affine_ball w hx hy
  exact ⟨q,t,r⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
