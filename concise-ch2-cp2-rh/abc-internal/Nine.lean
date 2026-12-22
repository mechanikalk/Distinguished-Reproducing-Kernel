import Height

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i a b d k m n p x y : X}

/-- For xy = 3 with x = 1+a and y = 2+b, we have ay+b = 1.
    The two possible partitions of the unit give the desired alternatives. -/
theorem count_prime_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m) :
    CountPrime Q e o m := by
  have g := an_group w
  have hn := rc_succ (count_one w) two
  have live := roc_live w hn three
  refine ⟨rc_succ hn three,live,fun me =>
    roc_live w (count_one w) two (rc_injective w three (g.reversible.toProbeSum.zero (ra_origin w) e).1 me),?_⟩
  intro x y hx hy xy
  have nx := fun h => live ((am_zero w xy).mpr (.inl h))
  have ny := fun h => live ((am_zero w xy).mpr (.inr h))
  obtain ⟨a,ha,ax⟩ := (rc_cases hx).resolve_left nx
  obtain ⟨u,hu,uy⟩ := (rc_cases hy).resolve_left ny
  rcases rc_cases hu with uo|⟨b,hb,bu⟩
  · exact .inr (am_rev ((rc_add_zero w uo).mp (an_swap w uy)))
  obtain ⟨t,ht,ay⟩ := cd_mul w ha hy
  have ty := ad_right w g ax ay am_one_left xy
  obtain ⟨v,tu⟩ := g.reversible.toProbeSum.total t u
  have vn := rc_injective w ((rc_add_step w uy tu).mp ty) three am_refl
  obtain ⟨r,tb⟩ := g.reversible.toProbeSum.total t b
  have re := rc_injective w ((rc_add_step w bu tb).mp ((ag_rows w am_refl am_refl vn).mp tu))
    two am_refl
  rcases count_partition w ht hb ((ag_rows w am_refl am_refl re).mp tb) with ⟨to',_⟩|⟨te,_⟩
  · have ao := ((am_zero w ay).mp to').resolve_right ny
    exact .inl (am_rev ((rc_add_zero w ao).mp (an_swap w ax)))
  exact .inr (factor_one w ha hy (am_move w ay am_refl am_refl te)).2

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

theorem abc_dilate (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : am_mul Q e o d x a) (dy : am_mul Q e o d y b) :
    Smaller Q e o x y ↔ Smaller Q e o a b := by
  refine ⟨?_,smaller_cancel w hx hy hd dx dy⟩
  rintro ⟨m,hm,nm,xm⟩
  obtain ⟨l,hl,dm⟩ := cd_mul w hd hm
  exact ⟨l,hl,aq_live w dm nd nm,ag_distrib w xm dx dm dy⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r s t x y z : X}

/-- A prime image containing the product meets exactly one factor.
    Thus the two indicators add to the indicator of the product. -/
theorem abc_radical_mul (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (cop : CountCoprime Q e o a b) (ab : am_mul Q e o a b n)
    (ar : AbcRadical Q e o a r) (bs : AbcRadical Q e o b s)
    (rs : am_mul Q e o r s t) : AbcRadical Q e o n t := by
  have hr := (abc_radical_iff w ha na).mp ar
  have hs := (abc_radical_iff w hb nb).mp bs
  refine abc_indicator_radical w (count_mul w ha hb ab)
    ⟨count_mul w hr.1 hs.1 rs,aq_live w rs hr.2.1 hs.2.1,?_⟩
  intro p hp
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨hitA,missA⟩ := hr.2.2 p hp
  obtain ⟨hitB,missB⟩ := hs.2.2 p hp
  constructor
  · intro pn
    rcases count_euclid w hp ha hb ab pn with pa|pb
    · have noB : ¬ CountDvd Q e o p b := fun pb => hp.2.2.1 (cop p hp.1 pa pb)
      exact tally_product w (hitA pa) (missB noB) rs (zero e).2
    have noA : ¬ CountDvd Q e o p a := fun pa => hp.2.2.1 (cop p hp.1 pa pb)
    exact tally_product w (missA noA) (hitB pb) rs (zero e).1
  intro miss
  have noA : ¬ CountDvd Q e o p a := fun pa => miss (cd_trans w pa ⟨b,hb,ab⟩)
  have noB : ¬ CountDvd Q e o p b := fun pb =>
    miss (cd_trans w pb ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩)
  exact tally_product w (missA noA) (missB noB) rs (zero o).1

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d l n r t x y : X}

theorem abc_leg_two_prime (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) : CountPrime Q e o d := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact ⟨rc_succ (count_one w) two,roc_live w (count_one w) two,
    fun de => am_one_live w (rc_injective w two zero de),
    fun _ _ ha hb => factor_two w ha hb two⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i j k l t u v x y z : X}

/-- Expand the two squares through the common product ac.
    The difference b may lie anywhere on the scalar axis. -/
theorem abc_axis_difference (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rc : Aligned Q e c)
    (sum : IntrinsicSum Q a b c) (plus : IntrinsicSum Q a c l)
    (aa : am_mul Q e o a a u) (cc : am_mul Q e o c c v)
    (bl : am_mul Q e o b l x) : IntrinsicSum Q u x v := by
  have rb := ad_axis w bl
  obtain ⟨d,ac,_⟩ := am_total w ra c
  obtain ⟨h,ba,_⟩ := am_total w rb a
  obtain ⟨m,bc,_⟩ := am_total w rb c
  have uh := ad_right w (an_group w) sum aa ba (aq_comm w ac rc)
  have dm := ad_right w (an_group w) sum ac bc cc
  exact az_rotate w uh (ag_distrib w plus ba bc bl) dm

theorem abc_square_difference (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (sum : IntrinsicSum Q a b c) (plus : IntrinsicSum Q a c l)
    (aa : am_mul Q e o a a u) (cc : am_mul Q e o c c v)
    (bl : am_mul Q e o b l x) : IntrinsicSum Q u x v :=
  abc_axis_difference w (cd_axis w ha) (cd_axis w hc) sum plus aa cc bl

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b c d h t x : X}

/-- Squaring three in 1+2=3 gives 1+2(3+1)=3².
    Here the factor 3+1 agrees with the supplied square of two. -/
theorem abc_odd_start (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (dd : am_mul Q e o d d h) (dh : am_mul Q e o d h b)
    (tt : am_mul Q e o t t c) : IntrinsicSum Q e b c := by
  have hd := rc_succ (count_one w) two
  have et := az_rotate w two (an_swap w three) ((ri_double w two).mp dd)
  obtain ⟨q,_,dt⟩ := cd_mul w hd (rc_succ hd three)
  have dq := ag_distrib w et (am_one_right w (cd_axis w hd)) dt dh
  have tq := ad_right w (an_group w) (an_swap w three) am_one_left dt tt
  exact az_rotate w (an_swap w three) dq tq

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d t h b c r : X}

/-- The two primes of 1 + 8 = 9 give radical 6. -/
theorem abc_nine_point (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d h) (eight : am_mul Q e o d h b)
    (nine : am_mul Q e o t t c) (six : am_mul Q e o d t r) :
    ∃ n, AbcPoint Q e o e b c n r := by
  have pd := abc_leg_two_prime w two
  have pt := count_prime_three w two three
  have dh := rpow_succ (rpow_one w (cd_axis w pd.1)) two four
  have db := rpow_succ dh three eight
  have tc := rpow_succ (rpow_one w (cd_axis w pt.1)) two nine
  have hb := abc_power_count w pd.1 db
  have nb := abc_power_live w pd.1 pd.2.1 db
  have hc := abc_power_count w pt.1 tc
  have nc := abc_power_live w pt.1 pt.2.1 tc
  have eb := abc_odd_start w two three four eight nine
  have cop : CountCoprime Q e o e b := by
    rintro p hp ⟨y,hy,py⟩ _
    exact (factor_one w hp hy py).1
  have power {p i x : X} (hp : CountPrime Q e o p) (pi : rpow_at Q e o p i x)
      (px : CountDvd Q e o p x) : AbcRadical Q e o x p := by
    refine ⟨hp.1,fun _ _ => ⟨?_,fun all =>
      all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) px⟩⟩
    intro py q hq nq cover qx
    have prime := (count_image_prime w hq nq).mpr cover
    exact cd_trans w (abc_prime_of_power w prime hp.1 pi qx) py
  obtain ⟨n,_,bc⟩ := cd_mul w hb hc
  have rad := abc_radical_mul w hb nb hc nc (abc_support_coprime w (count_one w) hb eb cop).2
    bc (power pd db ⟨h,abc_power_count w pd.1 dh,eight⟩) (power pt tc ⟨t,pt.1,nine⟩) six
  exact ⟨n,count_one w,hb,am_one_live w,nb,cop,eb,⟨b,am_one_left,bc⟩,rad⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

theorem abc_nine_strict (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hs : rc_count Q e o s)
    (ab : Within Q e o a b) (bs : Smaller Q e o b s) : Smaller Q e o a s :=
  (abc_order w hs ha).resolve_left (fun sa => read_no_back w bs (within_trans w sa ab))

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d t h j b c r x y z v : X}

/-- Factoring the difference of squares gives 9² = 1 + 8·10 = 1 + 5·16.
    Multiply by 9² and compare the resulting gap with 6⁴ = 16·9². -/
theorem abc_nine_gap (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d h) (five : IntrinsicSum Q h e j)
    (eight : am_mul Q e o d h b) (nine : am_mul Q e o t t c)
    (six : am_mul Q e o d t r) (ck : rpow_at Q e o c h x)
    (rk : rpow_at Q e o r h y) (jy : am_mul Q e o j y z) :
    Smaller Q e o z x := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have nt := roc_live w hd three
  have hh := count_mul w hd hd four
  have hj := rc_succ hh five
  have hb := count_mul w hd hh eight
  have hc := count_mul w ht ht nine
  have nc := aq_live w nine nt nt
  obtain ⟨U,hU,db⟩ := cd_mul w hd hb
  obtain ⟨A,hA,cc⟩ := cd_mul w hc hc
  have nA := aq_live w cc nc nc
  have dd := (ri_double w two).mp four
  have dh := rpow_succ (rpow_one w (cd_axis w hd)) two four
  have tc := rpow_succ (rpow_one w (cd_axis w ht)) two nine
  have cA := rpow_succ (rpow_one w (cd_axis w hc)) two cc
  have dU := rpow_add w dh dh dd (am_compose w four eight db)
  have tA := rpow_add w tc tc dd cc
  have UA := (rpow_product w six dU tA).mp rk
  have AA := (rpow_add_iff w cA cA dd).mp ck
  obtain ⟨L,_,dj⟩ := cd_mul w hd hj
  obtain ⟨G,_,jU⟩ := cd_mul w hj hU
  have de := am_one_right w (cd_axis w hd)
  have eb := abc_odd_start w two three four eight nine
  have bd := ag_distrib w five eight de dj
  have ec := az_rotate w two eb (an_swap w bd)
  have Lb := am_compose w (aq_comm w dj (cd_axis w hj)) db jU
  have eG := abc_square_difference w (count_one w) hc eb ec am_one_left cc
    (aq_comm w Lb (cd_axis w hb))
  have zA := ad_right w (an_group w) (an_swap w eG) (am_compose w jU UA jy) am_one_left AA
  exact ⟨A,hA,nA,zA⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d t h j b c r : X}

/-- The height of 1 + 8 = 9 is selected at index five. Since
    6² = 9·4, multiplying 4·6⁴ < 9⁴ by nine gives 6⁶ < 9⁵. -/
theorem abc_column_nine (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d h) (five : IntrinsicSum Q h e j)
    (eight : am_mul Q e o d h b) (nine : am_mul Q e o t t c)
    (six : am_mul Q e o d t r) : AbcEarlyHeight Q e o j c := by
  obtain ⟨n,point⟩ := abc_nine_point w two three four eight nine six
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  have hd := rc_succ (count_one w) two
  have hh := count_mul w hd hd four
  have add := ag_distrib w three four (am_one_right w (cd_axis w hd)) six
  have jr := (rc_add_step w two five).mp add
  obtain ⟨x,ck,hx,_⟩ := abc_power w hc nc hh
  obtain ⟨y,rk,hy,_⟩ := abc_power w hr nr hh
  obtain ⟨z,_,jy⟩ := cd_mul w (rc_succ hh five) hy
  have zx := abc_nine_gap w two three four five eight nine six ck rk jy
  obtain ⟨A,hA,hyA⟩ := cd_mul w hh hy
  have Ax := abc_nine_strict w hA hx
    ⟨y,hy,ad_right w (an_group w) five hyA am_one_left jy⟩ zx
  obtain ⟨M',_,rr⟩ := cd_mul w hr hr
  have ch := aq_comm w (aq_quad w six six four nine rr) (cd_axis w hc)
  obtain ⟨U,_,cA⟩ := cd_mul w hc hA
  obtain ⟨V,_,cx⟩ := cd_mul w hc hx
  have rd := rpow_succ (rpow_one w (cd_axis w hr)) two rr
  have rU := rpow_add w rd rk (an_swap w add) (am_compose w ch hyA cA)
  exact (abc_common_height w).mpr ⟨e,b,n,r,r,V,U,point,jr,rpow_succ ck five cx,rU,
    (abc_dilate w hA hx hc nc cA cx).mp Ax⟩

/-- Supply the height nine and its comparison at five directly.
    Examples using this starting point need no uniformity statement. -/
theorem abc_column_seed (w : rw_marked Q e o f M D P) :
    ∃ d t h j c, IntrinsicSum Q e e d ∧ IntrinsicSum Q d e t ∧ am_mul Q e o d d h ∧
      IntrinsicSum Q h e j ∧ am_mul Q e o t t c ∧ AbcEarlyHeight Q e o j c := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  obtain ⟨h,hh,four⟩ := cd_mul w hd hd
  obtain ⟨j,five⟩ := plus h e
  obtain ⟨b,_,eight⟩ := cd_mul w hd hh
  obtain ⟨c,_,nine⟩ := cd_mul w ht ht
  obtain ⟨r,_,six⟩ := cd_mul w hd ht
  have pick := abc_column_nine w two three four five eight nine six
  exact ⟨d,t,h,j,c,two,three,four,five,nine,pick⟩

end

#print axioms count_prime_three
#print axioms abc_dilate
#print axioms abc_radical_mul
#print axioms abc_leg_two_prime
#print axioms abc_axis_difference
#print axioms abc_square_difference
#print axioms abc_odd_start
#print axioms abc_nine_point
#print axioms abc_nine_strict
#print axioms abc_nine_gap
#print axioms abc_column_nine
#print axioms abc_column_seed

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.InternalAbc
