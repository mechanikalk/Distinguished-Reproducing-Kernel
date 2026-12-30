import CountPairing

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d h i k m n p q r x y : X}

/-- A small residue gives the exact last summand in the division graph. -/
theorem count_class_quotient (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hr : rc_count Q e o r) (rd : Smaller Q e o r d) :
    CongruentCount Q e o d p r ↔
      ∃ k a, rc_count Q e o k ∧ am_mul Q e o d k a ∧ IntrinsicSum Q a r p := by
  constructor
  · rintro ⟨k,t,s,⟨hk,_,_,a,dk,as'⟩,div⟩
    have start : CountDivision Q e o d r o r :=
      ⟨rc_null am_refl,hr,rd,o,am_zero_right w (cd_axis w hd),
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1⟩
    have sr := (residue_unique w hd div start).2
    exact ⟨k,a,hk,dk,(ag_rows w am_refl sr am_refl).mp as'⟩
  rintro ⟨k,a,hk,dk,ar⟩
  exact residue_symm (residue_add_multiple w hr hd nd hk dk (an_swap w ar))

/-- Multiplication by four is two successive doublings. -/
theorem count_class_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k a) : ∃ h, IntrinsicSum Q k k h ∧ IntrinsicSum Q h h a := by
  obtain ⟨h,_,nk⟩ := cd_mul w (rc_succ (count_one w) two) hk
  have g := an_group w
  exact ⟨h,ad_right w g two am_one_left am_one_left nk,
    ad_right w g (az_rotate w three two four) nk nk dk⟩

theorem count_prime_even (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x p) : SameRow Q p n := by
  have g := an_group w
  have hn := rc_succ (count_one w) two
  obtain ⟨a,_,nx⟩ := cd_mul w hn hx
  have ap := g.single (ad_right w g two am_one_left am_one_left nx) xx
  have ne : ¬ SameRow Q n e := fun same =>
    am_one_live w (rc_injective w two (g.reversible.toProbeSum.zero (ra_origin w) e).1 same)
  have xe := (hp.2.2.2 n x hn hx (am_move w nx am_refl am_refl ap)).resolve_left ne
  exact g.single ((ag_rows w xe xe am_refl).mp xx) two

/-- The only even prime is two. Division by four leaves the other
    primes in the classes one and three. -/
theorem count_prime_classes (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    (SameRow Q p n ∨ CongruentCount Q e o d p e) ∨ CongruentCount Q e o d p m := by
  have hm := rc_succ (rc_succ (count_one w) two) three
  have hd := rc_succ hm four
  have nd := roc_live w hm four
  obtain ⟨k,r,hk,hr,⟨b,hb,nb,rb⟩,a,dk,ar⟩ := residue_exists w hp.1 hd nd
  have pr := residue_symm (residue_add_multiple w hr hd nd hk dk (an_swap w ar))
  obtain ⟨h,kk,hh⟩ := count_class_double w two three four hk dk
  have ch := count_add w hk hk kk
  obtain ⟨c,hc,cb⟩ := (rc_cases hb).resolve_left nb
  have g := (an_group w).reversible.toProbeSum
  obtain ⟨s,rc⟩ := g.total r c
  have sm := rc_injective w ((rc_add_step w cb rc).mp rb) four am_refl
  have rm : Within Q e o r m := ⟨c,hc,(ag_rows w am_refl am_refl sm).mp rc⟩
  rcases odd_upper w three rm with rn|same
  · rcases odd_upper w two rn with re|same
    · rcases odd_upper w (g.zero (ra_origin w) e).1 re with ⟨v,hv,rv⟩|same
      · have ro := (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hv) rv).1
        have ap := (rc_add_zero w ro).mp ar
        exact .inl (.inl (count_prime_even w hp two ch ((ag_rows w am_refl am_refl ap).mp hh)))
      exact .inl (.inr (residue_trans w hd pr (residue_of_row w hd nd hr same)))
    obtain ⟨t,he⟩ := g.total h e
    have tt := raq_medial w hh two he he ((ag_rows w am_refl same am_refl).mp ar)
    exact .inl (.inl (count_prime_even w hp two (rc_succ ch he) tt))
  exact .inr (residue_trans w hd pr (residue_of_row w hd nd hr same))

/-- Two has the root one. For a prime 4k+1, pairing in the lower half
    gives a root of minus one. -/
theorem count_prime_root_classes (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d)
    (cl : SameRow Q p n ∨ CongruentCount Q e o d p e) : TurnRoot Q e o p := by
  rcases cl with pn|pe
  · exact ⟨e,e,p,count_one w,am_one_left,(ag_rows w am_refl am_refl (am_rev pn)).mp two,
      cd_self w hp.1⟩
  have hn := rc_succ (count_one w) two
  have hm := rc_succ hn three
  have ed : Smaller Q e o e d := ⟨m,hm,roc_live w hn three,an_swap w four⟩
  obtain ⟨k,a,hk,dk,ae⟩ :=
    (count_class_quotient w (rc_succ hm four) (roc_live w hm four) (count_one w) ed).mp pe
  obtain ⟨h,kk,hh⟩ := count_class_double w two three four hk dk
  exact count_root_one_mod_four w hp hk kk hh ae

/-- The prime case of the two-squares theorem, expressed by residues
    of counting rows. The statement has no orientation parameter. -/
theorem count_prime_squares_iff (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    SignedSquares Q e o p ↔ SameRow Q p n ∨ CongruentCount Q e o d p e := by
  constructor
  · intro sq
    exact (count_prime_classes w hp two three four).resolve_right
      (signed_squares_not_three w two three four sq)
  intro cl
  obtain ⟨i,hi⟩ := turn_exists w
  exact root_signed_squares w hi hp (count_prime_root_classes w hp two three four cl)

theorem count_prime_root_iff (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    TurnRoot Q e o p ↔ SameRow Q p n ∨ CongruentCount Q e o d p e := by
  obtain ⟨i,hi⟩ := turn_exists w
  exact (root_iff_squares w hi hp).trans (count_prime_squares_iff w hp two three four)

theorem count_prime_split_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    GaussianSplit Q e o i p ↔ SameRow Q p n ∨ CongruentCount Q e o d p e :=
  (count_prime_squares w hi hp).trans (count_prime_squares_iff w hp two three four)

theorem count_prime_gaussian_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    PrimeEquation Q e o i p ↔ CongruentCount Q e o d p m := by
  constructor
  · intro prime
    exact (count_prime_classes w hp two three four).resolve_left
      (fun cl => root_not_gaussian w hi hp (count_prime_root_classes w hp two three four cl) prime)
  intro pm
  have hm := rc_succ (rc_succ (count_one w) two) three
  have md : Smaller Q e o m d := ⟨e,count_one w,am_one_live w,four⟩
  obtain ⟨k,a,hk,dk,am'⟩ :=
    (count_class_quotient w (rc_succ hm four) (roc_live w hm four) hm md).mp pm
  exact count_prime_four_add_three w hi hp two three four hk dk am'

/-- At two, the conjugate factors 1+i and 1−i differ by the unit i. -/
theorem count_two_ramifies (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e p) :
    ∃ x y, PrimeEquation Q e o i x ∧ PrimeEquation Q e o i y ∧
      am_star Q e o x y ∧ am_mul Q e o x y p ∧ Associate Q e o i x y := by
  have ri := turn_axis w hi
  have ie := am_one_right w ri
  obtain ⟨j,_,ij,_,_⟩ := am_star_total w ri
  have inv := (turn_star w hi ij).2
  have unit := (unit_iff_norm w hi (gaussian_turn w hi)).mpr ⟨j,ij,inv⟩
  have g := an_group w
  obtain ⟨x,ei⟩ := g.reversible.toProbeSum.total e i
  obtain ⟨y,ej⟩ := g.reversible.toProbeSum.total e j
  have xy := ap_star_add w am_star_one ij ei ej
  have one : Whole Q e o e := .inl (count_one w)
  have xp := (norm_squares w hi one one ie ei am_one_left am_one_left two).1
  have px := count_prime_norm w hi hp ⟨e,e,i,one,one,ie,ei⟩ xp
  obtain ⟨t,xt,prod⟩ := xp
  obtain ⟨v,iy,_⟩ := am_total w ri y
  have vx := g.single (ag_distrib w ej ie inv iy) (an_swap w ei)
  exact ⟨x,y,px,prime_star w hi px xy,xy,
    am_move w prod am_refl (am_star_congr w xt xy am_refl) am_refl,
    associate_back w ⟨i,unit,am_move w iy am_refl am_refl vx⟩⟩

/-- If q and its conjugate are associates, divisibility of either factor
    of the norm of 1+ix implies divisibility of both. Their trace is two.
    Taking norms then forces the ordinary prime p to divide four. -/
theorem count_associated_two (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p) (hq : PrimeEquation Q e o i q)
    (qr : am_star Q e o q r) (prod : am_mul Q e o q r p)
    (ass : Associate Q e o i q r) : IntrinsicSum Q e e p := by
  have qp : NormAt Q e o q p := ⟨r,qr,prod⟩
  have sq := (gaussian_norm_squares w hi).mp ⟨q,hq.1,qp⟩
  obtain ⟨x,a,b,hx,xx,ae,k,hk,pk⟩ := squares_root w hp sq
  obtain ⟨u,ix,_⟩ := am_total w (turn_axis w hi) x
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,eu⟩ := plus e u
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨e,x,u,one,.inl hx,ix,eu⟩
  obtain ⟨t,zt,zb⟩ := (norm_squares w hi one (.inl hx) ix eu am_one_left xx (an_swap w ae)).1
  have ht := gaussian_star w hi hz zt
  have hr := prime_star w hi hq qr
  have qb : Divides Q e o i q b := divides_trans w hi ⟨r,hr.1,prod⟩
    ⟨k,gaussian_real w hi (.inl hk),pk⟩
  have dr := (prime_match w hi hq hr).mpr ass
  have both : Divides Q e o i q z ∧ Divides Q e o i q t := by
    rcases row_prime_divides_product w hi hq hz ht zb qb with dz|dt
    · exact ⟨dz,divides_trans w hi dr (divides_star w hi dz qr zt)⟩
    exact ⟨divides_trans w hi dr (divides_star w hi dt qr (am_star_rev w zt)),dt⟩
  obtain ⟨n,sum⟩ := plus z t
  have two := gaussian_trace w hi one (.inl hx) ix eu zt sum
  have hn := rc_succ (count_one w) two
  obtain ⟨v,hv,qv⟩ := (multiples_linear w hi q).1 both.1 both.2 sum
  obtain ⟨m,vm,hm⟩ := gaussian_norm w hi hv
  obtain ⟨j,_,nn⟩ := cd_mul w hn hn
  have pm := norm_mul w qp vm qv ⟨n,rc_self w hn,nn⟩
  have pn : CountDvd Q e o p n :=
    (count_euclid w hp hn hn nn ⟨m,hm,pm⟩).elim (fun h => h) (fun h => h)
  obtain ⟨s,hs,ps⟩ := pn
  have se := (factor_two w hp.1 hs two ps).resolve_left hp.2.2.1
  have np := am_congr w ps (am_one_right w (cd_axis w hp.1)) am_refl se
  exact (ag_rows w am_refl am_refl np).mp two

/-- Every conjugate prime factorization of two has the same associate
    class on both sides. No other ordinary prime has this property. -/
theorem count_prime_associate_iff (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p) (hq : PrimeEquation Q e o i q)
    (qr : am_star Q e o q r) (prod : am_mul Q e o q r p) :
    Associate Q e o i q r ↔ IntrinsicSum Q e e p := by
  refine ⟨count_associated_two w hi hp hq qr prod,?_⟩
  intro two
  obtain ⟨x,y,hx,hy,_,xy,ass⟩ := count_two_ramifies w hi hp two
  have matchX {u v : X} (hu : PrimeEquation Q e o i u) (hv : PrimeEquation Q e o i v)
      (uv : am_mul Q e o u v p) : Associate Q e o i u x := by
    rcases row_prime_divides_product w hi hu hx.1 hy.1 xy ⟨v,hv.1,uv⟩ with ux|uy
    · exact (prime_match w hi hu hx).mp ux
    exact associate_trans w hi ((prime_match w hi hu hy).mp uy) (associate_back w ass)
  have hr := prime_star w hi hq qr
  exact associate_trans w hi (matchX hq hr prod)
    (associate_back w (matchX hr hq (aq_comm w prod (gaussian_axis w hr.1))))

/-- Separate the two reducible cases. Two has associated conjugate prime
    factors. The class one modulo four has two distinct associate classes. -/
theorem count_prime_conjugates (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    (SameRow Q p n ↔ ∃ q r, PrimeEquation Q e o i q ∧ PrimeEquation Q e o i r ∧
      am_star Q e o q r ∧ am_mul Q e o q r p ∧ Associate Q e o i q r) ∧
    (CongruentCount Q e o d p e ↔ ∃ q r, PrimeEquation Q e o i q ∧ PrimeEquation Q e o i r ∧
      am_star Q e o q r ∧ am_mul Q e o q r p ∧ ¬ Associate Q e o i q r) := by
  have g := an_group w
  refine ⟨⟨fun pn => count_two_ramifies w hi hp
    ((ag_rows w am_refl am_refl (am_rev pn)).mp two),?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨q,r,hq,_,qr,prod,ass⟩
    exact g.single (count_associated_two w hi hp hq qr prod ass) two
  · intro pe
    have sq := (count_prime_squares_iff w hp two three four).mpr (.inr pe)
    obtain ⟨q,hq,qp⟩ := (gaussian_norm_squares w hi).mpr sq
    have prime := count_prime_norm w hi hp hq qp
    obtain ⟨r,qr,prod⟩ := qp
    refine ⟨q,r,prime,prime_star w hi prime qr,qr,prod,?_⟩
    intro ass
    have pn := g.single (count_associated_two w hi hp prime qr prod ass) two
    have hn := rc_succ (count_one w) two
    have hm := rc_succ hn three
    have hd := rc_succ hm four
    have nd : Smaller Q e o n d := ⟨n,hn,roc_live w (count_one w) two,az_rotate w three two four⟩
    have ed : Smaller Q e o e d := ⟨m,hm,roc_live w hn three,an_swap w four⟩
    have ne := residue_trans w hd (residue_of_row w hd (roc_live w hm four) hn (am_rev pn)) pe
    have same := residue_small_eq w hd hn (count_one w) nd ed ne
    exact am_one_live w (rc_injective w two (g.reversible.toProbeSum.zero (ra_origin w) e).1 same)
  rintro ⟨q,r,hq,_,qr,prod,diff⟩
  have sq := (gaussian_norm_squares w hi).mp ⟨q,hq.1,r,qr,prod⟩
  exact ((count_prime_squares_iff w hp two three four).mp sq).resolve_left
    (fun pn => diff ((count_prime_associate_iff w hi hp hq qr prod).mpr
      ((ag_rows w am_refl am_refl (am_rev pn)).mp two)))

#print axioms count_class_quotient
#print axioms count_class_double
#print axioms count_prime_even
#print axioms count_prime_classes
#print axioms count_prime_root_classes
#print axioms count_prime_squares_iff
#print axioms count_prime_root_iff
#print axioms count_prime_split_iff
#print axioms count_prime_gaussian_iff
#print axioms count_two_ramifies
#print axioms count_associated_two
#print axioms count_prime_associate_iff
#print axioms count_prime_conjugates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
