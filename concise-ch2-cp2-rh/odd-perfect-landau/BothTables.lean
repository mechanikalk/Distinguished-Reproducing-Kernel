import PathSums
import FirstReturns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

theorem op_pow_positive (w : rw_marked Q e o f M D P)
    (big : Smaller Q e o e a) : ¬ SameRow Q a o := by
  intro ao
  obtain ⟨d,hd,_,ed⟩ := big
  exact am_one_live w (ro_proper w (roc_nonnegative w (count_one w)) (roc_nonnegative w hd)
    ((ag_rows w am_refl am_refl ao).mp ed)).1

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n x : X}

/-- On count rows the compact diagonal reads the cube of the successor
    of the square. Reflecting the first input gives its inverse. -/
theorem op_dual_read (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (nn : am_mul Q e o n n b) (nc : am_mul Q e o n b c) :
    ac_compact Q e o x x c ∧ ∀ y, IntrinsicSum Q x y o →
      ∀ r, ac_partner Q e o y x r ↔ am_mul Q e o c r e := by
  have first : ac_compact Q e o x x c :=
    ⟨a,hs_pair_product w (rc_self w hx) xx,n,b,an_swap w ae,nn,nc⟩
  have live := roc_live w (count_mul w hx hx xx) ae
  have nz := aq_live w nc live (aq_live w nn live live)
  refine ⟨first,?_⟩
  intro y xy r
  refine ⟨?_,fun m => (hs_opposite_cells w (an_swap w xy)).mpr ⟨c,first,.inr m⟩⟩
  intro h
  obtain ⟨t,kt,inv⟩ := (hs_opposite_cells w (an_swap w xy)).mp h
  have tc := ac_compact_unique w kt first
  rcases inv with ⟨to',_⟩|tr
  · exact (nz (am_trans (am_rev tc) to')).elim
  exact am_move w tr tc am_refl am_refl

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If b is smaller than a, then b³ ≤ ba² < a³. The strict
    step uses the positive square of the larger count. -/
theorem op_dual_cube_order (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (aa : am_mul Q e o a a i) (ax : am_mul Q e o a i x)
    (bb : am_mul Q e o b b j) (by' : am_mul Q e o b j y)
    (xy : Within Q e o x y) : Within Q e o a b := by
  apply (op_bound w ha hb).resolve_right
  intro ba
  obtain ⟨c,hc,nc,bc⟩ := id ba
  have na : ¬ SameRow Q a o := fun ao => nc (ro_proper w (roc_nonnegative w hb)
    (roc_nonnegative w hc) ((ag_rows w am_refl am_refl ao).mp bc)).2
  have hi := count_mul w ha ha aa
  have bound : Within Q e o b a := ⟨c,hc,bc⟩
  have ji := op_mul_limits w ha hb bound bound bb aa
  obtain ⟨z,_,bi⟩ := cd_mul w hb hi
  have zx := op_growth_three_scale w hi (aq_live w aa na na) ba
    (aq_comm w bi (cd_axis w hi)) (aq_comm w ax (cd_axis w hi))
  exact read_no_back w zx (within_trans w xy (op_within_mul w hb ji by' bi))

theorem op_dual_cube (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (aa : am_mul Q e o a a i) (ax : am_mul Q e o a i x)
    (bb : am_mul Q e o b b j) (by' : am_mul Q e o b j y)
    (xy : SameRow Q x y) : SameRow Q a b :=
  count_bound_antisymm w
    (op_dual_cube_order w ha hb aa ax bb by' ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xy⟩)
    (op_dual_cube_order w hb ha bb by' aa ax ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev xy)⟩)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {A B : X → X → Prop}

/-- Starting from the mark of the unit, apply the same motion twice.
    Compare the resulting row with the compact diagonal. -/
def OPCompactMark (Q : X → X → Prop) (K : X → X → X → Prop)
    (x p : X) (A : X → X → Prop) : Prop :=
  ∃ b c v, A p b ∧ A b c ∧ K x x v ∧ SameRow Q c v

/-- Read the reflected cell on the partner. Three applications
    of the same motion must take its output back to the unit. -/
def OPPartnerMark (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (x : X) (A : X → X → Prop) : Prop :=
  ∃ y r a b c, IntrinsicSum Q x y o ∧ L y x r ∧ A r a ∧ A a b ∧ A b c ∧ SameRow Q c e

theorem op_compact_mark (w : rw_marked Q e o f M D P)
    (read : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (pair : pmv_pair Q A B) (ep : A e p) (hp : rc_count Q e o p)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n a) (na : am_mul Q e o n a u)
    (hit : ac_compact Q e o x x u) :
    OPCompactMark Q K x p A ↔ SameRow Q p n := by
  constructor
  · rintro ⟨b,c,v,pb,bc,kv,cv⟩
    have pp : am_mul Q e o p p b := am_of (am_exact w pair) ep pb
    have pc : am_mul Q e o p b c := am_of (am_exact w pair) ep bc
    exact op_dual_cube w hp hn pp pc nn na
      (am_trans cv (ac_compact_unique w ((read x x v).mp kv) hit))
  intro pn
  obtain ⟨b,pb⟩ := pair.1.1 p
  obtain ⟨c,bc⟩ := pair.1.1 b
  have ba := am_congr w (am_of (am_exact w pair) ep pb) nn pn pn
  exact ⟨b,c,u,pb,bc,(read x x u).mpr hit,am_congr w (am_of (am_exact w pair) ep bc) na pn ba⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {A B : X → X → Prop}

/-- Three applications carry r to the row of the cube times r. -/
theorem op_dual_apply (w : rw_marked Q e o f M D P)
    (pair : pmv_pair Q A B) (ep : A e p) (pp : am_mul Q e o p p b)
    (pb : am_mul Q e o p b c) (ra : A r a) (ai : A a i) (ij : A i j) :
    am_mul Q e o c r j :=
  am_compose w pb (am_compose w pp (am_of (am_exact w pair) ep ra)
    (am_of (am_exact w pair) ep ai)) (am_of (am_exact w pair) ep ij)

/-- The reciprocal cell alone selects the very same count mark. -/
theorem op_partner_mark (w : rw_marked Q e o f M D P)
    (read : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pair : pmv_pair Q A B) (ep : A e p) (hp : rc_count Q e o p)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n a) (na : am_mul Q e o n a u)
    (hit : ∀ y, IntrinsicSum Q x y o → ∀ r, ac_partner Q e o y x r ↔ am_mul Q e o u r e) :
    OPPartnerMark Q e o L x A ↔ SameRow Q p n := by
  constructor
  · rintro ⟨y,r,j,k,m,xy,lr,rj,jk,km,me⟩
    obtain ⟨b,hb,pp⟩ := cd_mul w hp hp
    obtain ⟨c,_,pb⟩ := cd_mul w hp hb
    have ur := (hit y xy r).mp ((read y x r).mp lr)
    have nr : ¬ SameRow Q r o := fun ro => am_one_live w ((am_zero w ur).mpr (.inr ro))
    have cr := am_move w (op_dual_apply w pair ep pp pb rj jk km) am_refl am_refl me
    exact op_dual_cube w hp hn pp pb nn na
      ((am_cancel w nr (am_reverse w cr) (am_reverse w ur)).mpr am_refl)
  intro pn
  obtain ⟨y,xy,_⟩ := (an_group w).inverse x
  obtain ⟨r,lr,_⟩ := (ac_total w y x).2
  obtain ⟨j,rj⟩ := pair.1.1 r
  obtain ⟨k,jk⟩ := pair.1.1 j
  obtain ⟨m,km⟩ := pair.1.1 k
  have pp := am_move w nn (am_rev pn) (am_rev pn) am_refl
  have pa := am_move w na (am_rev pn) am_refl am_refl
  exact ⟨y,r,j,k,m,xy,(read y x r).mpr lr,rj,jk,km,
    am_congr w (op_dual_apply w pair ep pp pa rj jk km) ((hit y xy r).mp lr) am_refl am_refl⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The image marked by the return can sit strictly inside
    an immediate image missing a prescribed positive row. -/
theorem op_dual_separate (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hz : rc_count Q e o z) (nz : ¬ SameRow Q z o) :
    ∃ x n p A B C E, rc_count Q e o x ∧ rc_count Q e o n ∧ CountEven Q e o x ∧
      (∀ j, Turn Q e o j → OPColumnReturn Q e j x n) ∧
      pmv_pair Q A B ∧ A e n ∧ pmv_pair Q C E ∧ C e p ∧
      ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) C) ∧
      Inside (RowMoved Q (rc_count Q e o) A) (RowMoved Q (rc_count Q e o) C) ∧
      (¬ RowMoved Q (rc_count Q e o) A p) ∧ (¬ RowMoved Q (rc_count Q e o) C z) ∧
      ¬ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  obtain ⟨x,p,hx,⟨g,hg,_,zg⟩,even,hp,xp,all⟩ := op_first_row_split w hz
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have hn := rc_succ ha ae
  obtain ⟨A,B,pair,en⟩ := (ra_axis w (cd_axis w hn)).resolve_left (roc_live w ha ae)
  have ab := pmv_of pair
  obtain ⟨first,miss⟩ := all i hi
  have whole := op_first_row_whole w hi hx xx ae first
  obtain ⟨C,E,ce,ep,imm,⟨b,hit,cb⟩,_⟩ := first
  have ret := op_column_return w hi hx xx ae
  have pn := cd_move w ((count_image_action w ce ep b).mp cb) am_refl
    (am_rev ((ret b).mp hit))
  refine ⟨x,n,p,A,B,C,E,hx,hn,even,fun _ hj => (op_column_return w hj hx xx ae n).mpr am_refl,
    ab,en,ce,ep,imm,?_,?_,?_,?_⟩
  · exact fun {t} at' => (count_image_action w ce ep t).mpr
      (cd_trans w pn ((count_image_action w ab en t).mp at'))
  · exact fun ap => miss ((ret p).mpr (cd_antisymm w ((count_image_action w ab en p).mp ap) pn))
  · exact fun cz => read_no_back w xp (within_trans w
      (divisor_within w hp nz ((count_image_action w ce ep z).mp cz)) ⟨g,hg,zg⟩)
  exact fun cover => miss (whole.mpr ((count_action_cover w ab en).mpr cover))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {A B : X → X → Prop}

/-- The two observations independently recognize the column return.
    The input and the motion are fixed before either test. -/
theorem op_dual_test (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ x p A B, rc_count Q e o x → rc_count Q e o p → pmv_pair Q A B → A e p →
      (OPCompactMark Q K x p A ↔ OPColumnReturn Q e i x p) ∧
      (OPPartnerMark Q e o L x A ↔ OPColumnReturn Q e i x p) := by
  intro x p A B hx hp pair ep
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have hn := rc_succ ha ae
  obtain ⟨b,hb,nn⟩ := cd_mul w hn hn
  obtain ⟨c,_,nc⟩ := cd_mul w hn hb
  obtain ⟨kc,lc⟩ := op_dual_read w hx xx ae nn nc
  have back : SameRow Q p n ↔ OPColumnReturn Q e i x p :=
    (show SameRow Q p n ↔ SameRow Q n p from ⟨am_rev,am_rev⟩).trans
      (op_column_return w hi hx xx ae p).symm
  exact ⟨(op_compact_mark w kr pair ep hp hn nn nc kc).trans back,
    (op_partner_mark w lr pair ep hp hn nn nc lc).trans back⟩

/-- Both readings can agree while the image they select sits
    strictly inside a different immediate image. Both miss z. -/
theorem op_dual_strict (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    ∀ z, rc_count Q e o z → (¬ SameRow Q z o) →
      ∃ x n p A B C E, rc_count Q e o x ∧ rc_count Q e o n ∧ CountEven Q e o x ∧
        pmv_pair Q A B ∧ A e n ∧ OPCompactMark Q K x n A ∧ OPPartnerMark Q e o L x A ∧
        pmv_pair Q C E ∧ C e p ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) C) ∧
        Inside (RowMoved Q (rc_count Q e o) A) (RowMoved Q (rc_count Q e o) C) ∧
        (¬ RowMoved Q (rc_count Q e o) A p) ∧ (¬ RowMoved Q (rc_count Q e o) C z) ∧
        (¬ RowMoved Q (rc_count Q e o) A z) ∧
        ¬ ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) := by
  intro z hz nz
  obtain ⟨x,n,p,A,B,C,E,hx,hn,even,ret,ab,en,ce,ep,imm,sub,miss,cz,gap⟩ :=
    op_dual_separate w hi hz nz
  obtain ⟨left,right⟩ := op_dual_test w kr lr hi x n A B hx hn ab en
  exact ⟨x,n,p,A,B,C,E,hx,hn,even,ab,en,left.mpr (ret i hi),right.mpr (ret i hi),
    ce,ep,imm,sub,miss,cz,fun az => cz (sub az),gap⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {A B : X → X → Prop}

/-- A common test row packs all earlier possibilities into one
    incidence question. There is no bound in the image statement. -/
theorem op_dual_landau (w : rw_marked Q e o f M D P)
    (kr : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lr : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (hi : Turn Q e o i) :
    (∀ z, rc_count Q e o z → (¬ SameRow Q z o) →
      ∃ x p A B, rc_count Q e o x ∧ pmv_pair Q A B ∧ A e p ∧
        OPCompactMark Q K x p A ∧ OPPartnerMark Q e o L x A ∧
        ImmediateRowImage Q (rc_count Q e o) (RowMoved Q (rc_count Q e o) A) ∧
        ¬ RowMoved Q (rc_count Q e o) A z) ↔
    (∀ m, rc_count Q e o m → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) := by
  constructor
  · intro separate m hm
    obtain ⟨c,hc,mm⟩ := cd_mul w hm hm
    obtain ⟨k,ce⟩ := (an_group w).reversible.toProbeSum.total c e
    obtain ⟨z,hz,nz,all⟩ := count_common_multiple w (rc_succ hc ce)
    obtain ⟨x,p,A,B,hx,pair,ep,compact,_,imm,miss⟩ := separate z hz nz
    have hp := (count_prime_motion w).mpr ⟨A,B,pair,ep,imm⟩
    have ret := (op_dual_test w kr lr hi x p A B hx hp.1 pair ep).1.mp compact
    obtain ⟨a,_,xx⟩ := cd_mul w hx hx
    obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
    have ap := (ag_rows w am_refl am_refl ((op_column_return w hi hx xx ae p).mp ret)).mp ae
    refine ⟨x,a,p,hx,(op_bound w hx hm).resolve_left ?_,xx,ap,hp⟩
    intro xm
    have pk := (op_shift w (an_swap w ap) (an_swap w ce)).mpr (op_mul_limits w hm hx xm xm xx mm)
    exact miss ((count_image_action w pair ep z).mpr (all p hp.1 hp.2.1 pk))
  intro many z hz nz
  obtain ⟨x,a,n,hx,zx,xx,ae,hn⟩ := many z hz
  obtain ⟨A,B,pair,en,imm⟩ := (count_prime_motion w).mp hn
  obtain ⟨compact,partner⟩ := op_dual_test w kr lr hi x n A B hx hn.1 pair en
  have ret := (op_column_return w hi hx xx ae n).mpr am_refl
  refine ⟨x,n,A,B,hx,pair,en,compact.mpr ret,partner.mpr ret,imm,?_⟩
  intro moved
  obtain ⟨g,hg,_,xg⟩ := pairing_below w ae (count_square_bound w hx xx)
  exact read_no_back w zx (within_trans w ⟨g,hg,xg⟩
    (divisor_within w hn.1 nz ((count_image_action w pair en z).mp moved)))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At a first encounter, agreement of amplitudes at each divisor
    suffices. A strict cofactor supplies a path of different norm
    through the very same divisor, at the given shift. -/
theorem op_first_diamond (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rt : Aligned Q e t) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (even : CountEven Q e o x) (xi : IntrinsicSum Q x i z) (first : OPFirstRow Q e o i x p) :
    OPColumnReturn Q e i x p ↔
      ∀ g h u y j v k, Divides Q e o i u z →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t g u y j →
        Via Q e o (Gaussian Q e o i) (ac_compact Q e o) (ac_partner Q e o) t h u v k →
        SameRow Q y v := by
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have nb := roc_live w ha ae
  refine ((op_first_row_whole w hi hx xx ae first).trans
    (count_image_prime w (rc_succ ha ae) nb).symm).trans ?_
  constructor
  · exact fun prime _ _ _ _ _ _ _ uz path _ =>
      (op_via_obstruction w hi path uz ((op_line w hi hx xx ae xi).2.2.mp prime)).elim
  intro agree
  obtain ⟨l,hl,ll⟩ := even
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have dx : CountDvd Q e o d x := ⟨l,hl,(ri_double w two).mpr ll⟩
  obtain ⟨hp,xp,q,hq,pq⟩ := (op_first_row_test w hi two hx dx xx ae).mp first
  have large := op_large w hx nx xx ae hp xp hq pq
  rcases hs_row_cases w q e with qe|ne
  · exact large.2.2.2.mpr qe
  have nq := fun qo => nb ((am_zero w pq).mpr (.inr qo))
  obtain ⟨r,hr,s,hs,rs⟩ := count_prime_factor w hq nq ne
  obtain ⟨m,_,pr⟩ := cd_mul w hp.1 hr.1
  obtain ⟨g,h,u,hg,hh,gp,hr',gh,uz⟩ :=
    (op_pair w hi hx xx ae xi hp.1 hr.1 pr).mp ⟨s,hs,am_compose w pr rs pq⟩
  obtain ⟨_,_,_,_,⟨y,j,left⟩,⟨v,k,right⟩,compare⟩ :=
    op_row_diamond w hi rt (count_prime_norm w hi hp hg gp) (count_prime_norm w hi hr hh hr') gp hr' gh
  have eq := (compare y j v k left right).1.mp (agree g h u y j v k uz left right)
  exact (large.2.1 (cd_move w (show CountDvd Q e o r q from ⟨s,hs,rs⟩) (am_rev eq) am_refl)).elim

end

#print axioms op_pow_positive
#print axioms op_dual_read
#print axioms op_dual_cube_order
#print axioms op_dual_cube
#print axioms OPCompactMark
#print axioms OPPartnerMark
#print axioms op_compact_mark
#print axioms op_dual_apply
#print axioms op_partner_mark
#print axioms op_dual_separate
#print axioms op_dual_test
#print axioms op_dual_strict
#print axioms op_dual_landau
#print axioms op_first_diamond
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
