import CountQuadratic
import CountResidue

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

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

theorem count_prime_three_mod_four (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (h : CongruentCount Q e o d p m) :
    PrimeEquation Q e o i p :=
  (count_prime_stays_gaussian w hi hp).mpr (fun sq => signed_squares_not_three w two three four sq h)

theorem count_prime_four_add_three (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (hk : rc_count Q e o k)
    (dk : am_mul Q e o d k a) (sum : IntrinsicSum Q a m p) :
    PrimeEquation Q e o i p := by
  have hm := rc_succ (rc_succ (count_one w) two) three
  exact count_prime_three_mod_four w hi hp two three four
    (residue_symm (residue_add_multiple w hm (rc_succ hm four) (roc_live w hm four) hk dk
      (an_swap w sum)))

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

theorem gaussian_prime_three (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) : PrimeEquation Q e o i m := by
  have hm := rc_succ (rc_succ (count_one w) two) three
  exact count_prime_three_mod_four w hi (count_prime_three w two three) two three four
    (residue_refl w hm (rc_succ hm four) (roc_live w hm four))

#print axioms residue_of_row
#print axioms residue_small_eq
#print axioms square_two_step
#print axioms count_square_mod_four
#print axioms signed_square_mod_four
#print axioms signed_squares_not_three
#print axioms count_prime_three_mod_four
#print axioms count_prime_four_add_three
#print axioms count_prime_three
#print axioms gaussian_prime_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
