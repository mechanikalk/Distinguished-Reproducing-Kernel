import DivisorReadings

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
variable {e o f i a b p t x y z : X}

/-- A product of two Gaussian nonunits. The factors may be associates. -/
def GaussianSplit (Q : X → X → Prop) (e o i p : X) : Prop :=
  ∃ x y, Gaussian Q e o i x ∧ Gaussian Q e o i y ∧
    (¬ LatticeUnit Q e o i x) ∧ (¬ LatticeUnit Q e o i y) ∧ am_mul Q e o x y p

/-- A sum of two squares on the signed-count axis. -/
def SignedSquares (Q : X → X → Prop) (e o p : X) : Prop :=
  ∃ x y a b, Whole Q e o x ∧ Whole Q e o y ∧
    am_mul Q e o x x a ∧ am_mul Q e o y y b ∧ IntrinsicSum Q a b p

theorem row_norm_transport (w : rw_marked Q e o f M D P)
    (xa : NormAt Q e o x a) (ab : SameRow Q a b) : NormAt Q e o x b := by
  obtain ⟨u,xu,prod⟩ := xa
  exact ⟨u,xu,am_move w prod am_refl am_refl ab⟩

/-- The representation by signed squares is independent of the orientation. -/
theorem gaussian_norm_squares (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    (∃ z, Gaussian Q e o i z ∧ NormAt Q e o z p) ↔ SignedSquares Q e o p := by
  constructor
  · rintro ⟨z,⟨x,y,u,hx,hy,iy,xu⟩,zp⟩
    obtain ⟨a,xx,_⟩ := am_total w (am_star_axis w (whole_real w hx)) x
    obtain ⟨b,yy,_⟩ := am_total w (am_star_axis w (whole_real w hy)) y
    obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    have cp := norm_unique w (norm_squares w hi hx hy iy xu xx yy ab).1 zp
    exact ⟨x,y,a,b,hx,hy,xx,yy,(ag_rows w am_refl am_refl cp).mp ab⟩
  rintro ⟨x,y,a,b,hx,hy,xx,yy,ab⟩
  obtain ⟨u,iy,_⟩ := am_total w (turn_axis w hi) y
  obtain ⟨z,xu⟩ := (an_group w).reversible.toProbeSum.total x u
  exact ⟨z,⟨x,y,u,hx,hy,iy,xu⟩,(norm_squares w hi hx hy iy xu xx yy ab).1⟩

/-- An ordinary prime norm forces the Gaussian prime equation. -/
theorem count_prime_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hz : Gaussian Q e o i z)
    (zp : NormAt Q e o z p) : PrimeEquation Q e o i z := by
  apply (prime_iff_atom w hi).mpr
  refine ⟨hz,fun zo => hp.2.1 ((norm_zero w zp).mpr zo),
    fun unit => hp.2.2.1 (norm_unique w zp (unit_norm w hi unit)),?_⟩
  intro x y hx hy xy
  obtain ⟨a,xa,ha⟩ := gaussian_norm w hi hx
  obtain ⟨b,yb,hb⟩ := gaussian_norm w hi hy
  rcases hp.2.2.2 a b ha hb (norm_mul w xa yb xy zp) with ae|be
  · exact .inl ((unit_iff_norm w hi hx).mpr (row_norm_transport w xa ae))
  exact .inr ((unit_iff_norm w hi hy).mpr (row_norm_transport w yb be))

/-- If two counts different from one multiply to p², both have row p.
    Euclid's lemma locates a copy of p, and cancellation leaves a product p. -/
theorem count_prime_square_pair (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a e) (nb : ¬ SameRow Q b e)
    (ab : am_mul Q e o a b t) (pp : am_mul Q e o p p t) :
    SameRow Q a p ∧ SameRow Q b p := by
  have cancel {u v : X} (hv : rc_count Q e o v) (nv : ¬ SameRow Q v e)
      (uv : am_mul Q e o u v t) (pu : CountDvd Q e o p u) :
      SameRow Q u p ∧ SameRow Q v p := by
    obtain ⟨k,hk,pk⟩ := pu
    obtain ⟨r,kv,_⟩ := am_total w (am_star_axis w (rc_self w hk)) v
    obtain ⟨s,pr,_⟩ := am_total w (ad_axis w pk) r
    have st := am_congr w (am_compose w pk kv pr) uv am_refl am_refl
    have kvp := am_move w kv am_refl am_refl ((am_cancel w hp.2.1 pr pp).mpr st)
    have ke := (hp.2.2.2 k v hk hv kvp).resolve_right nv
    exact ⟨am_congr w pk (am_one_right w (ad_axis w pk)) am_refl ke,
      am_congr w am_one_left kvp (am_rev ke) am_refl⟩
  rcases count_euclid w hp ha hb ab ⟨p,hp.1,pp⟩ with pa|pb
  · exact cancel hb nb ab pa
  obtain ⟨bp,ap⟩ := cancel ha na (aq_comm w ab (am_star_axis w (rc_self w hb))) pb
  exact ⟨ap,bp⟩

/-- In every nonunit factorization of an ordinary prime, each factor
    has that prime as its norm. -/
theorem count_prime_factor_norms (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hx : Gaussian Q e o i x) (hy : Gaussian Q e o i y)
    (nx : ¬ LatticeUnit Q e o i x) (ny : ¬ LatticeUnit Q e o i y)
    (xy : am_mul Q e o x y p) : NormAt Q e o x p ∧ NormAt Q e o y p := by
  obtain ⟨a,xa,ha⟩ := gaussian_norm w hi hx
  obtain ⟨b,yb,hb⟩ := gaussian_norm w hi hy
  obtain ⟨t,pp,_⟩ := am_total w (am_star_axis w (rc_self w hp.1)) p
  have ab := norm_mul w xa yb xy ⟨p,rc_self w hp.1,pp⟩
  obtain ⟨ap,bp⟩ := count_prime_square_pair w hp ha hb
    (fun ae => nx ((unit_iff_norm w hi hx).mpr (row_norm_transport w xa ae)))
    (fun be => ny ((unit_iff_norm w hi hy).mpr (row_norm_transport w yb be))) ab pp
  exact ⟨row_norm_transport w xa ap,row_norm_transport w yb bp⟩

theorem gaussian_split_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) :
    GaussianSplit Q e o i p ↔ ∃ z, Gaussian Q e o i z ∧ NormAt Q e o z p := by
  constructor
  · rintro ⟨x,y,hx,hy,nx,ny,xy⟩
    exact ⟨x,hx,(count_prime_factor_norms w hi hp hx hy nx ny xy).1⟩
  rintro ⟨x,hx,⟨y,star,xy⟩⟩
  have hy := gaussian_star w hi hx star
  have xp : NormAt Q e o x p := ⟨y,star,xy⟩
  have yp : NormAt Q e o y p := ⟨x,am_star_rev w star,aq_comm w xy (gaussian_axis w hy)⟩
  exact ⟨x,y,hx,hy,fun unit => hp.2.2.1 (norm_unique w xp (unit_norm w hi unit)),
    fun unit => hp.2.2.1 (norm_unique w yp (unit_norm w hi unit)),xy⟩

theorem count_prime_squares (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) : GaussianSplit Q e o i p ↔ SignedSquares Q e o p :=
  (gaussian_split_norm w hi hp).trans (gaussian_norm_squares w hi)

/-- In one orientation the count primes 2 and 5 are the norms of
    1+i and 2+i. Both Gaussian prime proofs use the general norm criterion. -/
theorem count_prime_examples (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    ∃ n d m x y, IntrinsicSum Q e e n ∧ am_mul Q e o n n d ∧
      IntrinsicSum Q d e m ∧ IntrinsicSum Q e i x ∧ IntrinsicSum Q n i y ∧
      CountPrime Q e o n ∧ CountPrime Q e o m ∧ NormAt Q e o x n ∧ NormAt Q e o y m ∧
      PrimeEquation Q e o i x ∧ PrimeEquation Q e o i y := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  have zero := (g.reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨n,two⟩ := plus e e
  have hn := rc_succ (count_one w) two
  have nn := roc_live w (count_one w) two
  obtain ⟨d,square,_⟩ := am_total w (am_star_axis w (rc_self w hn)) n
  have hd := count_mul w hn hn square
  obtain ⟨m,five⟩ := plus d e
  have pn : CountPrime Q e o n :=
    ⟨hn,nn,fun ne => am_one_live w (rc_injective w two zero ne),
      fun _ _ ha hb => factor_two w ha hb two⟩
  have pm : CountPrime Q e o m :=
    ⟨rc_succ hd five,roc_live w hd five,fun me =>
      ((am_zero w square).mp (rc_injective w five zero me)).elim nn nn,
      fun _ _ ha hb => factor_five w ha hb two square five⟩
  obtain ⟨x,ei⟩ := plus e i
  obtain ⟨y,ni⟩ := plus n i
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w (turn_axis w hi)
  have xn := (norm_squares w hi one one ie ei am_one_left am_one_left two).1
  have ym := (norm_squares w hi (.inl hn) one ie ni square am_one_left five).1
  exact ⟨n,d,m,x,y,two,square,five,ei,ni,pn,pm,xn,ym,
    count_prime_norm w hi pn ⟨e,e,i,one,one,ie,ei⟩ xn,
    count_prime_norm w hi pm ⟨n,e,i,.inl hn,one,ie,ni⟩ ym⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i a b d k m n p x y : X}

/-- Equal rows of counts have the same residue for every positive modulus. -/
theorem residue_of_row (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (nd : ¬ SameRow Q d o) (hx : rc_count Q e o x) (xy : SameRow Q x y) :
    CongruentCount Q e o d x y :=
  residue_add_multiple w hx hd nd (rc_null am_refl) (am_zero_right w (cd_axis w hd))
    ((rc_add_zero w am_refl).mpr xy)

/-- Below the modulus, the quotient can be zero and the input is the remainder. -/
theorem residue_small_eq (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xd : Smaller Q e o x d) (yd : Smaller Q e o y d)
    (xy : CongruentCount Q e o d x y) : SameRow Q x y := by
  have start {u : X} (hu : rc_count Q e o u) (ud : Smaller Q e o u d) :
      CountDivision Q e o d u o u :=
    ⟨rc_null am_refl,hu,ud,o,am_zero_right w (cd_axis w hd),
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) u).1⟩
  obtain ⟨q,t,r,left,right⟩ := xy
  exact am_trans (residue_unique w hd (start hx xd) left).2
    (residue_unique w hd right (start hy yd)).2

/-- Expanding (x+2)² as x²+4(x+1) gives the two-step period. -/
theorem square_two_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (hx : rc_count Q e o x)
    (xn : IntrinsicSum Q x n y) (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b) :
    CongruentCount Q e o d a b := by
  have g := an_group w
  have hn := rc_succ (count_one w) two
  have hm := rc_succ hn three
  have hd := rc_succ hm four
  have hy := count_add w hx hn xn
  have double := az_rotate w three two four
  obtain ⟨v,_,nn⟩ := cd_mul w hn hn
  have sq := am_move w nn am_refl am_refl
    (g.single (ad_right w g two am_one_left am_one_left nn) double)
  obtain ⟨t,_,nx⟩ := cd_mul w hn hx
  obtain ⟨u,_,xy⟩ := cd_mul w hx hy
  obtain ⟨s,_,ny⟩ := cd_mul w hn hy
  obtain ⟨h,_,dx⟩ := cd_mul w hd hx
  obtain ⟨k,xe⟩ := g.reversible.toProbeSum.total x e
  have hk := rc_succ hx xe
  obtain ⟨r,_,dk⟩ := cd_mul w hd hk
  have at' := ag_distrib w xn xx (aq_comm w nx (cd_axis w hx)) xy
  have td := ag_distrib w xn nx sq ny
  have us := ad_right w g xn xy ny yy
  have tt := ad_right w g double nx nx dx
  have hd' := ag_distrib w xe dx (am_one_right w (cd_axis w hd)) dk
  have ar := az_rotate w at' (az_rotate w tt td hd') us
  exact residue_add_multiple w (count_mul w hx hx xx) hd (roc_live w hm four) hk dk ar

theorem count_square_mod_four (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) :
    CongruentCount Q e o d a o ∨ CongruentCount Q e o d a e := by
  have hn := rc_succ (count_one w) two
  have hm := rc_succ hn three
  have hd := rc_succ hm four
  have nd := roc_live w hm four
  refine row_count_descent w (fun y => ∀ b, am_mul Q e o y y b →
    CongruentCount Q e o d b o ∨ CongruentCount Q e o d b e) ?_ hx a xx
  intro y hy ih b yy
  have hb := count_mul w hy hy yy
  rcases rc_cases hy with yo|⟨r,hr,ry⟩
  · exact .inl (residue_of_row w hd nd hb ((am_zero w yy).mpr (.inl yo)))
  rcases rc_cases hr with ro|⟨u,hu,ur⟩
  · have ye := am_rev ((rc_add_zero w ro).mp (an_swap w ry))
    exact .inr (residue_of_row w hd nd hb (am_congr w yy am_one_left ye ye))
  have un := az_rotate w ur two ry
  obtain ⟨s,_,uu⟩ := cd_mul w hu hu
  have bs := residue_symm (square_two_step w two three four hu un uu yy)
  rcases ih u hu ⟨n,hn,roc_live w (count_one w) two,un⟩ s uu with so|se
  · exact .inl (residue_trans w hd bs so)
  exact .inr (residue_trans w hd bs se)

/-- The square of a negative signed count agrees with the square of its magnitude. -/
theorem signed_square_mod_four (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (hx : Whole Q e o x) (xx : am_mul Q e o x x a) :
    CongruentCount Q e o d a o ∨ CongruentCount Q e o d a e := by
  rcases hx with h|⟨y,hy,yx⟩
  · exact count_square_mod_four w two three four h xx
  obtain ⟨t,_,yy⟩ := cd_mul w hy hy
  obtain ⟨u,yx',_⟩ := am_total w (cd_axis w hy) x
  have tu := ag_distrib w yx yy yx' (am_zero_right w (cd_axis w hy))
  have ua := ad_right w (an_group w) yx yx' xx am_zero_left
  exact count_square_mod_four w two three four hy
    (am_move w yy am_refl am_refl (an_unique w (an_swap w tu) ua))

/-- Two residues in {0,1} sum to a residue in {0,1,2}. All three are
    strictly below four, so none can give the same remainder as three. -/
theorem signed_squares_not_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (sq : SignedSquares Q e o p) :
    ¬ CongruentCount Q e o d p m := by
  intro pm
  obtain ⟨x,y,a,b,hx,hy,xx,yy,ab⟩ := sq
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have hn := rc_succ (count_one w) two
  have hm := rc_succ hn three
  have hd := rc_succ hm four
  have nn := roc_live w (count_one w) two
  have nm := roc_live w hn three
  have nd := roc_live w hm four
  have separate {u : X} (hu : rc_count Q e o u) (ud : Smaller Q e o u d)
      (ne : ¬ SameRow Q m u) (pu : CongruentCount Q e o d p u) : False :=
    ne (residue_small_eq w hd hm hu ⟨e,count_one w,am_one_live w,four⟩ ud
      (residue_trans w hd (residue_symm pm) pu))
  have one := separate (count_one w) ⟨m,hm,nm,an_swap w four⟩
    (fun me => nn (rc_injective w three (zero e).1 me))
  rcases signed_square_mod_four w two three four hx xx with ao|ae
  · rcases signed_square_mod_four w two three four hy yy with bo|be
    · exact separate (rc_null am_refl) ⟨d,hd,nd,(zero d).1⟩ nm
        (residue_add w hd nd ao bo ab (zero o).1)
    exact one (residue_add w hd nd ao be ab (zero e).1)
  rcases signed_square_mod_four w two three four hy yy with bo|be
  · exact one (residue_add w hd nd ae bo ab (zero e).2)
  exact separate hn ⟨n,hn,nn,az_rotate w three two four⟩
    (fun mn => am_one_live w (g.cancel three (zero n).2 mn))
    (residue_add w hd nd ae be ab two)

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
variable {e o f i p x y z a b c d q r u v : X}

/-- The compact diagonal base at a count x is 1+x². Test whether this
    base is a multiple of p. Equivalently x squares to minus one modulo p. -/
def TurnRoot (Q : X → X → Prop) (e o p : X) : Prop :=
  ∃ x a b, rc_count Q e o x ∧ am_mul Q e o x x a ∧
    IntrinsicSum Q a e b ∧ CountDvd Q e o p b

/-- A count prime cannot divide x+i. Doubling the real coordinate
    determines it from the trace and leaves p times an integer equal to one. -/
theorem root_column (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (hx : rc_count Q e o x) (xi : IntrinsicSum Q x i z) :
    ¬ Divides Q e o i p z := by
  rintro ⟨v,⟨a,b,u,ha,hb,ib,au⟩,pv⟩
  have rp := cd_axis w hp.1
  have ri := turn_axis w hi
  have one : Whole Q e o e := .inl (count_one w)
  have ie := am_one_right w ri
  obtain ⟨c,pa,_⟩ := am_total w rp a
  obtain ⟨d,pb,_⟩ := am_total w rp b
  obtain ⟨t,pu,_⟩ := am_total w rp u
  obtain ⟨l,pi',_⟩ := am_total w rp i
  have it := az_exchange w pi' (aq_comm w pi' ri) ib pb pu
  have ct := ag_distrib w au pa pu pv
  obtain ⟨s,_,zs,_,_⟩ := am_star_total w (an_sum_axis w (cd_axis w hx) ri xi)
  obtain ⟨m,sum⟩ := (an_group w).reversible.toProbeSum.total z s
  have cc := gaussian_trace w hi (whole_mul w (.inl hp.1) ha pa)
    (whole_mul w (.inl hp.1) hb pb) it ct zs sum
  have xx := gaussian_trace w hi (.inl hx) one ie xi zs sum
  have cx := ri_half_unique w cc xx am_refl
  have ti := (an_group w).cancel ((ag_rows w cx am_refl am_refl).mp ct) xi am_refl
  obtain ⟨j,_,ij,_,_⟩ := am_star_total w ri
  have ni : ¬ SameRow Q i o := fun h =>
    am_one_live w ((norm_zero w ⟨j,ij,(turn_star w hi ij).2⟩).mpr h)
  have pe := am_move w pb am_refl am_refl ((am_cancel w ni it ie).mpr ti)
  have unit : LatticeUnit Q e o i p :=
    ⟨gaussian_real w hi (.inl hp.1),b,gaussian_real w hi hb,pe⟩
  obtain ⟨h,ph,prod⟩ := unit_norm w hi unit
  have pp := am_move w prod am_refl (am_star_congr w ph (rc_self w hp.1) am_refl) am_refl
  exact hp.2.2.1 (factor_one w hp.1 hp.1 pp).1

/-- The norm of x+i is the base from the diagonal at x. Conjugation
    fixes p, so divisibility of either factor would give both. -/
theorem root_witness (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (root : TurnRoot Q e o p) :
    ∃ z t b, Gaussian Q e o i z ∧ Gaussian Q e o i t ∧ am_star Q e o z t ∧
      am_mul Q e o z t b ∧ Divides Q e o i p b ∧
      (¬ Divides Q e o i p z) ∧ ¬ Divides Q e o i p t := by
  obtain ⟨x,a,b,hx,xx,ae,k,hk,pk⟩ := root
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have hz : Gaussian Q e o i z := ⟨x,e,i,.inl hx,one,ie,xi⟩
  obtain ⟨t,zt,prod⟩ := (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  have nz := root_column w hi hp hx xi
  exact ⟨z,t,b,hz,gaussian_star w hi hz zt,zt,prod,⟨k,gaussian_real w hi (.inl hk),pk⟩,
    nz,fun pt => nz (divides_star w hi pt (rc_self w hp.1) (am_star_rev w zt))⟩

/-- Compute the gcd of p and x+i. If it were a unit, the conjugate of
    x+i would be divisible by p. If the cofactor were a unit, x+i would
    be divisible by p. This constructs a factorization without deciding
    an arbitrary existence proposition by contradiction. -/
theorem root_split (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (root : TurnRoot Q e o p) : GaussianSplit Q e o i p := by
  obtain ⟨z,t,b,hz,ht,_,prod,pb,nz,nt⟩ := root_witness w hi hp root
  obtain ⟨d,hd,⟨u,hu,du⟩,dz,gen⟩ :=
    row_euclidean_generator w hi (gaussian_real w hi (.inl hp.1)) hz
  have nd : ¬ SameRow Q d o := fun h => hp.2.1 ((am_zero w du).mpr (.inl h))
  refine ⟨d,u,hd,hu,?_,fun unit =>
    nz (divides_trans w hi ((reverse_factor w nd hu du).mpr unit) dz),du⟩
  rintro ⟨_,v,hv,dv⟩
  exact nt (generator_cancel w hi
    (fun S lin sp sz => lin.2 hv (gen S lin sp sz) (am_reverse w dv)) ht prod pb)

theorem root_signed_squares (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (root : TurnRoot Q e o p) : SignedSquares Q e o p :=
  (count_prime_squares w hi hp).mp (root_split w hi hp root)

/-- The unit and the second count give the diagonal bases 2 and 5. -/
theorem root_examples (w : rw_marked Q e o f M D P) :
    ∃ n d m, IntrinsicSum Q e e n ∧ am_mul Q e o n n d ∧ IntrinsicSum Q d e m ∧
      CountPrime Q e o n ∧ CountPrime Q e o m ∧ TurnRoot Q e o n ∧ TurnRoot Q e o m := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨n,d,m,_,_,two,nn,five,_,_,pn,pm,_⟩ := count_prime_examples w hi
  exact ⟨n,d,m,two,nn,five,pn,pm,⟨e,e,n,count_one w,am_one_left,two,cd_self w pn.1⟩,
    n,d,m,pn.1,nn,five,cd_self w pm.1⟩

/-- Two counts sharing a remainder are simultaneously divisible
    by the modulus. Subtract the first multiple and add the second. -/
theorem residue_dvd_transport (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (xy : CongruentCount Q e o d x y)
    (dx : CountDvd Q e o d x) : CountDvd Q e o d y := by
  obtain ⟨q,t,r,⟨hq,hr,_,a,dq,ar⟩,ht,_,_,b,dt,br⟩ := xy
  exact cd_add w ⟨t,ht,dt⟩ (cd_diff w hd hr ⟨q,hq,dq⟩ dx ar) br

theorem residue_zero_dvd (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (xo : CongruentCount Q e o d x o) : CountDvd Q e o d x :=
  residue_dvd_transport w hd (residue_symm xo) (cd_zero w hd am_refl)

theorem root_magnitude (w : rw_marked Q e o f M D P)
    (hx : Whole Q e o x) (xx : am_mul Q e o x x a) :
    ∃ n, rc_count Q e o n ∧ am_mul Q e o n n a := by
  rcases hx with h|⟨y,hy,yx⟩
  · exact ⟨x,h,xx⟩
  obtain ⟨t,_,yy⟩ := cd_mul w hy hy
  obtain ⟨u,yx',_⟩ := am_total w (cd_axis w hy) x
  have tu := ag_distrib w yx yy yx' (am_zero_right w (cd_axis w hy))
  have ua := ad_right w (an_group w) yx yx' xx am_zero_left
  exact ⟨y,hy,am_move w yy am_refl am_refl (an_unique w (an_swap w tu) ua)⟩

/-- A common divisor of the coordinates has its square dividing p. -/
theorem root_coprime (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b) (ab : IntrinsicSum Q a b p)
    (hd : rc_count Q e o d) (dx : CountDvd Q e o d x) (dy : CountDvd Q e o d y) :
    SameRow Q d e := by
  obtain ⟨s,hs,dd⟩ := cd_mul w hd hd
  have square {u v : X} (du : CountDvd Q e o d u) (uu : am_mul Q e o u u v) :
      CountDvd Q e o s v := by
    obtain ⟨k,hk,dk⟩ := du
    obtain ⟨j,hj,kk⟩ := cd_mul w hk hk
    exact ⟨j,hj,aq_quad w dk dk dd kk uu⟩
  obtain ⟨c,hc,sc⟩ := cd_add w (square dx xx) (square dy yy) ab
  rcases hp.2.2.2 s c hs hc sc with se|ce
  · exact (factor_one w hd hd (am_move w dd am_refl am_refl se)).1
  have sp := am_congr w (am_one_right w (cd_axis w hs)) sc am_refl (am_rev ce)
  rcases hp.2.2.2 d d hd hd (am_move w dd am_refl am_refl sp) with h|h
  · exact h
  exact h

/-- If p divides the second coordinate, it divides the first square
    and hence the first coordinate. This contradicts coprimality. -/
theorem root_denominator (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xx : am_mul Q e o x x a) (yy : am_mul Q e o y y b) (ab : IntrinsicSum Q a b p) :
    CountCoprime Q e o y p := by
  rintro d hd dy ⟨k,hk,dk⟩
  rcases hp.2.2.2 d k hd hk dk with de|ke
  · exact de
  have dp := am_congr w (am_one_right w (cd_axis w hd)) dk am_refl (am_rev ke)
  have py := cd_move w dy dp am_refl
  have pb := cd_trans w py ⟨y,hy,yy⟩
  have pa := cd_diff w hp.1 (count_mul w hx hx xx) pb (cd_self w hp.1) (an_swap w ab)
  have px := (count_euclid w hp hx hx xx pa).elim (fun h => h) (fun h => h)
  exact am_trans dp (root_coprime w hp xx yy ab hp.1 px py)

/-- Normalize the second coordinate to one modulo p. Multiplying the
    representation by the square of its inverse gives the desired root. -/
theorem squares_root (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (sq : SignedSquares Q e o p) : TurnRoot Q e o p := by
  obtain ⟨r,s,a,b,hr,hs,rr,ss,ab⟩ := sq
  obtain ⟨x,hx,xx⟩ := root_magnitude w hr rr
  obtain ⟨y,hy,yy⟩ := root_magnitude w hs ss
  obtain ⟨t,ht,v,yt,ve⟩ :=
    count_inverse w hy hp.1 hp.2.1 (root_denominator w hp hx hy xx yy ab)
  obtain ⟨u,hu,xt⟩ := cd_mul w hx ht
  obtain ⟨c,hc,uu⟩ := cd_mul w hu hu
  have hv := count_mul w hy ht yt
  obtain ⟨d,_,vv⟩ := cd_mul w hv hv
  obtain ⟨m,hm,tt⟩ := cd_mul w ht ht
  obtain ⟨n,_,pm⟩ := cd_mul w hp.1 hm
  have cd := ad_right w (an_group w) ab (aq_quad w xt xt xx tt uu) (aq_quad w yt yt yy tt vv) pm
  have de := residue_mul w hp.1 hp.2.1 ve ve vv am_one_left
  obtain ⟨l,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have nl := residue_add_right w hp.1 hp.2.1 de hc (an_swap w cd) (an_swap w ce)
  exact ⟨u,c,l,hu,uu,ce,residue_dvd_transport w hp.1 nl ⟨m,hm,pm⟩⟩

theorem root_iff_squares (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) : TurnRoot Q e o p ↔ SignedSquares Q e o p :=
  ⟨root_signed_squares w hi hp,squares_root w hp⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d h p u v x y z : X}

/-- If x and y have the same remainder, their counting gap is
    a multiple of the modulus. Cancel the remainder first. -/
theorem residue_gap_dvd (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (hz : rc_count Q e o z)
    (xz : IntrinsicSum Q x z y) (xy : CongruentCount Q e o d x y) :
    CountDvd Q e o d z := by
  obtain ⟨q,t,r,⟨hq,_,_,a,dq,ar⟩,ht,_,_,b,dt,br⟩ := xy
  have g := an_group w
  obtain ⟨s,az⟩ := g.reversible.toProbeSum.total a z
  have sb := g.cancel (az_rotate w (an_swap w ar) az xz) (an_swap w br) am_refl
  exact cd_diff w hd hz ⟨q,hq,dq⟩ ⟨t,ht,dt⟩ ((ag_rows w am_refl am_refl sb).mp az)

/-- A positive count strictly below the modulus is its own nonzero remainder. -/
theorem fixed_small_nonmultiple (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xd : Smaller Q e o x d) :
    ¬ CountDvd Q e o d x := by
  rintro ⟨k,hk,dk⟩
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ox := residue_add_multiple w (rc_null am_refl) hd nd hk dk (zero x).1
  exact nx (residue_small_eq w hd hx (rc_null am_refl) xd ⟨d,hd,nd,(zero d).1⟩ (residue_symm ox))

/-- With u+1=x and x+1=v, the identity uv+1=x² factors the
    unit congruence into divisibility of one of the two neighbors. -/
theorem fixed_unit_factors (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hu : rc_count Q e o u)
    (ue : IntrinsicSum Q u e x) (xe : IntrinsicSum Q x e v)
    (xx : am_mul Q e o x x a) (ae : CongruentCount Q e o p a e) :
    CountDvd Q e o p u ∨ CountDvd Q e o p v := by
  have hx := rc_succ hu ue
  have hv := rc_succ hx xe
  obtain ⟨t,ht,uv⟩ := cd_mul w hu hv
  obtain ⟨r,_,ux⟩ := cd_mul w hu hx
  have ru := ag_distrib w xe ux (am_one_right w (cd_axis w hu)) uv
  have rx := ad_right w (an_group w) ue ux am_one_left xx
  have te := (rc_add_step w ue ru).mp rx
  exact count_euclid w hp hu hv uv (residue_gap_dvd w hp.1 ht (an_swap w te) (residue_symm ae))

/-- In the lower half of the nonzero rows, excluding the unit, both
    neighbors lie strictly between zero and p. Neither is divisible by p. -/
theorem fixed_root_exclusion (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hh : rc_count Q e o h)
    (double : IntrinsicSum Q h h d) (pred : IntrinsicSum Q d e p)
    (hx : rc_count Q e o x) (ex : Smaller Q e o e x)
    (xh : Within Q e o x h) (xx : am_mul Q e o x x a) :
    ¬ CongruentCount Q e o p a e := by
  intro ae
  obtain ⟨u,hu,nu,eu⟩ := ex
  have ue := an_swap w eu
  obtain ⟨r,hr,xr⟩ := xh
  have nh : ¬ SameRow Q h o := fun ho =>
    roc_live w hu ue (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl ho).mp xr)).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,xe⟩ := plus x e
  obtain ⟨s,rs⟩ := plus r h
  have hs := count_add w hr hh rs
  have ns : ¬ SameRow Q s o := fun so =>
    nh (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hh)
      ((ag_rows w am_refl am_refl so).mp rs)).2
  have xs := az_rotate w xr rs double
  rcases fixed_unit_factors w hp hu ue xe xx ae with pu|pv
  · obtain ⟨m,hm,um⟩ := within_trans w
      (show Within Q e o u x from ⟨e,count_one w,ue⟩) (show Within Q e o x d from ⟨s,hs,xs⟩)
    obtain ⟨n,me⟩ := plus m e
    exact fixed_small_nonmultiple w hp.1 hp.2.1 hu nu
      ⟨n,rc_succ hm me,roc_live w hm me,az_rotate w um me pred⟩ pu
  exact fixed_small_nonmultiple w hp.1 hp.2.1 (rc_succ hx xe) (roc_live w hx xe)
    ⟨s,hs,ns,an_swap w (az_rotate w (an_swap w xs) xe pred)⟩ pv

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b m n p t x y : X}

/-- A common remainder modulo p gives congruence modulo every
    positive divisor of p, even when that remainder exceeds the divisor. -/
theorem crt_restrict (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : CountDvd Q e o m p) (xy : CongruentCount Q e o p x y) :
    CongruentCount Q e o m x y := by
  obtain ⟨q,t,r,⟨hq,hr,_,a,pq,ar⟩,ht,_,_,b,pt,br⟩ := xy
  obtain ⟨i,hi,mi⟩ := cd_trans w mp ⟨q,hq,pq⟩
  obtain ⟨j,hj,mj⟩ := cd_trans w mp ⟨t,ht,pt⟩
  exact residue_trans w hm (residue_symm (residue_add_multiple w hr hm nm hi mi (an_swap w ar)))
    (residue_add_multiple w hr hm nm hj mj (an_swap w br))

/-- Scale a multiple of n which represents one modulo m by the target a. -/
theorem crt_term (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n) (nm : ¬ SameRow Q m o)
    (cop : CountCoprime Q e o n m) (ha : rc_count Q e o a) :
    ∃ u, rc_count Q e o u ∧ CongruentCount Q e o m u a ∧ CountDvd Q e o n u := by
  obtain ⟨k,hk,p,nk,pe⟩ := count_inverse w hn hm nm cop
  obtain ⟨u,hu,pa⟩ := cd_mul w (count_mul w hn hk nk) ha
  have np : CountDvd Q e o n p := ⟨k,hk,nk⟩
  exact ⟨u,hu,residue_mul_right w hm nm pe ha pa am_one_left,cd_trans w np ⟨a,ha,pa⟩⟩

end

#print axioms GaussianSplit
#print axioms SignedSquares
#print axioms row_norm_transport
#print axioms gaussian_norm_squares
#print axioms count_prime_norm
#print axioms count_prime_square_pair
#print axioms count_prime_factor_norms
#print axioms gaussian_split_norm
#print axioms count_prime_squares
#print axioms count_prime_examples
#print axioms residue_of_row
#print axioms residue_small_eq
#print axioms square_two_step
#print axioms count_square_mod_four
#print axioms signed_square_mod_four
#print axioms signed_squares_not_three
#print axioms count_prime_three
#print axioms TurnRoot
#print axioms root_column
#print axioms root_witness
#print axioms root_split
#print axioms root_signed_squares
#print axioms root_examples
#print axioms residue_dvd_transport
#print axioms residue_zero_dvd
#print axioms root_magnitude
#print axioms root_coprime
#print axioms root_denominator
#print axioms squares_root
#print axioms root_iff_squares
#print axioms residue_gap_dvd
#print axioms fixed_small_nonmultiple
#print axioms fixed_unit_factors
#print axioms fixed_root_exclusion
#print axioms crt_restrict
#print axioms crt_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
