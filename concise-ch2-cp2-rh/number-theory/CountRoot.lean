import CountProgression
import CountInverse
import RHPrimeStar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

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

theorem root_not_gaussian (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) (root : TurnRoot Q e o p) : ¬ PrimeEquation Q e o i p := by
  obtain ⟨z,t,b,hz,ht,_,prod,pb,nz,nt⟩ := root_witness w hi hp root
  exact fun prime => (row_prime_divides_product w hi prime hz ht prod pb).elim nz nt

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

#print axioms TurnRoot
#print axioms root_column
#print axioms root_witness
#print axioms root_not_gaussian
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
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
