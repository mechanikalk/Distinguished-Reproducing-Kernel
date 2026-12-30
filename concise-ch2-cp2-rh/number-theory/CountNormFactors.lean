import CountMultiplicity
import CountClass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t x y z : X}

def CountEven (Q : X → X → Prop) (e o n : X) : Prop :=
  ∃ k, rc_count Q e o k ∧ IntrinsicSum Q k k n

/-- Test the multiplicities of primes in the residue class m modulo d.
    In the two-squares criterion m is three and d is four. -/
def EvenMultiplicities (Q : X → X → Prop) (e o m d x : X) : Prop :=
  ∀ p j, CountPrime Q e o p → CongruentCount Q e o d p m →
    CountMultiplicity Q e o p x j → CountEven Q e o j

/-- A sum of equal counts cannot be the unit. -/
theorem even_predecessor_live (w : rw_marked Q e o f M D P)
    (je : IntrinsicSum Q j e k) (even : CountEven Q e o k) : ¬ SameRow Q j o := by
  intro jo
  have ke := am_rev ((rc_add_zero w jo).mp (an_swap w je))
  obtain ⟨r,hr,rr⟩ := even
  rcases count_partition w hr hr ((ag_rows w am_refl am_refl ke).mp rr) with ⟨ro,re⟩|⟨re,ro⟩
  · exact am_one_live w (am_trans (am_rev re) ro)
  exact am_one_live w (am_trans (am_rev re) ro)

/-- Adding two is the same as adding one to both summands. In reverse,
    a doubled count with two predecessors has a nonzero half. -/
theorem even_two_steps (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (je : IntrinsicSum Q j e k) (ke : IntrinsicSum Q k e l) :
    CountEven Q e o j ↔ CountEven Q e o l := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨n,two⟩ := plus e e
  have jn := az_rotate w je two ke
  constructor
  · rintro ⟨r,hr,rr⟩
    obtain ⟨s,re⟩ := plus r e
    exact ⟨s,rc_succ hr re,raq_medial w rr two re re jn⟩
  rintro ⟨s,hs,ss⟩
  have ns : ¬ SameRow Q s o := fun so => roc_live w (rc_succ hj je) ke
    (am_trans (am_rev ((rc_add_zero w so).mp ss)) so)
  obtain ⟨r,hr,re⟩ := (rc_cases hs).resolve_left ns
  obtain ⟨a,rr⟩ := plus r r
  obtain ⟨b,an'⟩ := plus a n
  have bl := g.single (raq_medial w rr two re re an') ss
  have aj := g.cancel (an_swap w an') (an_swap w jn) bl
  exact ⟨r,hr,(ag_rows w am_refl am_refl aj).mp rr⟩

/-- Products of represented counts are represented by Gaussian products. -/
theorem signed_squares_mul (w : rw_marked Q e o f M D P)
    (hx : SignedSquares Q e o x) (hy : SignedSquares Q e o y)
    (xy : am_mul Q e o x y z) : SignedSquares Q e o z := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨u,hu,ux⟩ := (gaussian_norm_squares w hi).mpr hx
  obtain ⟨v,hv,vy⟩ := (gaussian_norm_squares w hi).mpr hy
  obtain ⟨t,uv,_⟩ := am_total w (gaussian_axis w hu) v
  have ht := gaussian_mul w hi hu hv uv
  obtain ⟨s,ts,_⟩ := gaussian_norm w hi ht
  have sz := am_congr w (norm_mul w ux vy uv ts) xy am_refl am_refl
  exact (gaussian_norm_squares w hi).mp ⟨t,ht,row_norm_transport w ts sz⟩

theorem signed_squares_square (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x y) : SignedSquares Q e o y :=
  ⟨x,o,y,o,.inl hx,.inl (rc_null am_refl),xx,am_zero_left,
    (rc_add_zero w am_refl).mpr am_refl⟩

/-- Removing two copies of a prime decreases a positive product. -/
theorem norm_pair_drop (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hb : rc_count Q e o b) (nx : ¬ SameRow Q x o)
    (pb : am_mul Q e o p b a) (pa : am_mul Q e o p a x) :
    Smaller Q e o b x := by
  obtain ⟨s,hs,pp⟩ := cd_mul w hp.1 hp.1
  have se : ¬ SameRow Q s e := fun h =>
    hp.2.2.1 (factor_one w hp.1 hp.1 (am_move w pp am_refl am_refl h)).1
  exact cd_drop w hb hs nx (aq_comm w (am_compose w pp pb pa) (cd_axis w hb)) se

/-- A count prime that remains Gaussian prime divides a norm only by
    dividing its Gaussian argument. The norm of the quotient gives the
    representation after removing two copies of the count prime. -/
theorem norm_remove_pair (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p) (gp : PrimeEquation Q e o i p)
    (sq : SignedSquares Q e o x) (div : CountDvd Q e o p x) :
    ∃ a b, rc_count Q e o a ∧ rc_count Q e o b ∧
      am_mul Q e o p a x ∧ am_mul Q e o p b a ∧ SignedSquares Q e o b := by
  obtain ⟨z,hz,zt,star,prod⟩ := (gaussian_norm_squares w hi).mpr sq
  obtain ⟨a,ha,pa⟩ := div
  have ht := gaussian_star w hi hz star
  have pz : Divides Q e o i p z := by
    rcases row_prime_divides_product w hi gp hz ht prod
        ⟨a,gaussian_real w hi (.inl ha),pa⟩ with yes|pt
    · exact yes
    exact divides_star w hi pt (rc_self w hp.1) (am_star_rev w star)
  obtain ⟨v,hv,pv⟩ := pz
  obtain ⟨b,vb,hb⟩ := gaussian_norm w hi hv
  obtain ⟨s,_,pp⟩ := cd_mul w hp.1 hp.1
  have sb := norm_mul w ⟨p,rc_self w hp.1,pp⟩ vb pv ⟨zt,star,prod⟩
  obtain ⟨u,hu,pb⟩ := cd_mul w hp.1 hb
  obtain ⟨t,_,pu⟩ := cd_mul w hp.1 hu
  have ua := (am_cancel w hp.2.1 pu pa).mpr (am_rev (am_assoc w pp pb sb pu))
  exact ⟨a,b,ha,hb,pa,am_move w pb am_refl am_refl ua,
    (gaussian_norm_squares w hi).mp ⟨v,hv,vb⟩⟩

theorem norm_tally_strip (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (pa : am_mul Q e o p a x) (t : CountMultiplicity Q e o p x j) :
    ∃ k, CountMultiplicity Q e o p a k ∧ IntrinsicSum Q k e j := by
  obtain ⟨k,h,tk,hit,kh⟩ := tally_strip w (hit_weight w p) t hp ha pa
  have he := (hit.resolve_right (fun bad => bad.1 am_refl)).2
  exact ⟨k,tk,(ag_rows w am_refl he am_refl).mp kh⟩

/-- Descent on the represented count, removing a pair at every nonzero
    multiplicity. The terminal multiplicity is the zero row. -/
theorem norm_multiplicity_even (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hp : CountPrime Q e o p) (gp : PrimeEquation Q e o i p)
    (sq : SignedSquares Q e o x) (t : CountMultiplicity Q e o p x j) :
    CountEven Q e o j := by
  refine row_count_descent w (fun y => SignedSquares Q e o y → ∀ l,
    CountMultiplicity Q e o p y l → CountEven Q e o l) ?_ (tally_input w t).1 sq j t
  intro y _ ih sy l tl
  rcases hs_row_cases w l o with lo|nl
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev lo)⟩
  obtain ⟨a,b,ha,hb,pa,pb,sb⟩ :=
    norm_remove_pair w hi hp gp sy ((multiplicity_support w hp tl).mpr nl)
  obtain ⟨r,tr,re⟩ := norm_tally_strip w hp ha pa tl
  obtain ⟨s,ts,se⟩ := norm_tally_strip w hp hb pb tr
  have drop := norm_pair_drop w hp hb (tally_input w tl).2 pb pa
  exact (even_two_steps w (tally_output w (hit_weight w p) ts) se re).mp (ih b hb drop sb s ts)

/-- Removing an untested prime leaves every tested tally unchanged. -/
theorem even_multiplicities_other (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hp : CountPrime Q e o p) (miss : ¬ CongruentCount Q e o d p m)
    (pa : am_mul Q e o p a x) (test : EvenMultiplicities Q e o m d x) :
    EvenMultiplicities Q e o m d a := by
  intro q j hq qm tj
  have pq : ¬ SameRow Q p q := fun same =>
    miss (residue_trans w hd (residue_of_row w hd nd hp.1 same) qm)
  have hit : PrimeHit Q e o q p o := .inr ⟨pq,am_refl⟩
  exact test q j hq qm (tally_push w hp hit tj pa ((rc_add_zero w am_refl).mpr am_refl))

/-- A tested prime dividing the count has at least two occurrences.
    Otherwise its multiplicity would be the unit. -/
theorem even_multiplicities_repeat (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pm : CongruentCount Q e o d p m)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (pa : am_mul Q e o p a x) (test : EvenMultiplicities Q e o m d x) :
    CountDvd Q e o p a := by
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) ha na
  obtain ⟨k,je⟩ := (an_group w).reversible.toProbeSum.total j e
  have hit : PrimeHit Q e o p p e := .inl ⟨am_refl,am_refl⟩
  have even := test p k hp pm (tally_push w hp hit tj pa je)
  exact (multiplicity_support w hp tj).mpr (even_predecessor_live w je even)

/-- Removing a pair subtracts two hits at its own row and no hits
    at every other row, preserving all the parity constraints. -/
theorem even_multiplicities_pair (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pb : am_mul Q e o p b a)
    (pa : am_mul Q e o p a x) (test : EvenMultiplicities Q e o m d x) :
    EvenMultiplicities Q e o m d b := by
  intro q j hq qm tj
  rcases hs_row_cases w p q with pq|no
  · have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨k,je⟩ := plus j e
    obtain ⟨l,ke⟩ := plus k e
    have hit : PrimeHit Q e o q p e := .inl ⟨pq,am_refl⟩
    have tl := tally_push w hp hit (tally_push w hp hit tj pb je) pa ke
    exact (even_two_steps w (tally_output w (hit_weight w q) tj) je ke).mpr (test q l hq qm tl)
  have hit : PrimeHit Q e o q p o := .inr ⟨no,am_refl⟩
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) j).2
  exact test q j hq qm (tally_push w hp hit (tally_push w hp hit tj pb zero) pa zero)

/-- Descend by a represented prime or by the square of a prime that
    remains Gaussian prime. Multiply the representations on the return. -/
theorem even_multiplicities_squares (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) (test : EvenMultiplicities Q e o m d x) :
    SignedSquares Q e o x := by
  refine row_count_descent w (fun y => (¬ SameRow Q y o) →
    EvenMultiplicities Q e o m d y → SignedSquares Q e o y) ?_ hx nx test
  intro y hy ih ny check
  rcases hs_row_cases w y e with ye|ne
  · exact signed_squares_square w (count_one w)
      (am_move w am_one_left am_refl am_refl (am_rev ye))
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hy ny ne
  have na : ¬ SameRow Q a o := fun ao => ny ((am_zero w pa).mpr (.inr ao))
  rcases count_prime_classes w hp two three four with cl|pm
  · have sp := (count_prime_squares_iff w hp two three four).mpr cl
    have hm := rc_succ (rc_succ (count_one w) two) three
    have ta := even_multiplicities_other w (rc_succ hm four) (roc_live w hm four)
      hp (signed_squares_not_three w two three four sp) pa check
    have drop := cd_drop w ha hp.1 ny (aq_comm w pa (cd_axis w ha)) hp.2.2.1
    exact signed_squares_mul w sp (ih a ha drop na ta) pa
  obtain ⟨b,hb,pb⟩ := even_multiplicities_repeat w hp pm ha na pa check
  have nb : ¬ SameRow Q b o := fun bo => na ((am_zero w pb).mpr (.inr bo))
  have tb := even_multiplicities_pair w hp pb pa check
  have sb := ih b hb (norm_pair_drop w hp hb ny pb pa) nb tb
  obtain ⟨s,_,pp⟩ := cd_mul w hp.1 hp.1
  exact signed_squares_mul w (signed_squares_square w hp.1 pp) sb (am_compose w pp pb pa)

/-- The two-squares theorem for all counts. At zero the representation
    is 0²+0² and there is no finite multiplicity tally to test. -/
theorem count_two_squares (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (two : IntrinsicSum Q e e n)
    (three : IntrinsicSum Q n e m) (four : IntrinsicSum Q m e d) :
    SignedSquares Q e o x ↔ ∀ p j, CountPrime Q e o p → CongruentCount Q e o d p m →
      CountMultiplicity Q e o p x j → ∃ k, rc_count Q e o k ∧ IntrinsicSum Q k k j := by
  constructor
  · intro sq p j hp pm tj
    obtain ⟨i,hi⟩ := turn_exists w
    exact norm_multiplicity_even w hi hp (count_prime_three_mod_four w hi hp two three four pm) sq tj
  intro test
  rcases hs_row_cases w x o with xo|nx
  · exact signed_squares_square w (rc_null am_refl)
      (am_move w am_zero_left am_refl am_refl (am_rev xo))
  exact even_multiplicities_squares w hx nx two three four test

/-- Equivalently, test the coordinates of any single simultaneous
    factorization of the count. -/
theorem factorization_two_squares (w : rw_marked Q e o f M D P)
    {F : X → X → Prop} (fac : CountFactorization Q e o x F)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m)
    (four : IntrinsicSum Q m e d) :
    SignedSquares Q e o x ↔ ∀ p j, CountPrime Q e o p → CongruentCount Q e o d p m →
      F p j → ∃ k, rc_count Q e o k ∧ IntrinsicSum Q k k j := by
  have test := count_two_squares w (factorization_input w fac).1 two three four
  exact ⟨fun sq p j hp pm hit => test.mp sq p j hp pm ((factorization_reads w fac p j).mp hit),
    fun h => test.mpr (fun p j hp pm tj => h p j hp pm ((factorization_reads w fac p j).mpr tj))⟩

#print axioms CountEven
#print axioms EvenMultiplicities
#print axioms even_predecessor_live
#print axioms even_two_steps
#print axioms signed_squares_mul
#print axioms signed_squares_square
#print axioms norm_pair_drop
#print axioms norm_remove_pair
#print axioms norm_tally_strip
#print axioms norm_multiplicity_even
#print axioms even_multiplicities_other
#print axioms even_multiplicities_repeat
#print axioms even_multiplicities_pair
#print axioms even_multiplicities_squares
#print axioms count_two_squares
#print axioms factorization_two_squares
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
