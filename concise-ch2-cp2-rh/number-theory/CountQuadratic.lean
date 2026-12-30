import CountEuclid
import RHPrimeFive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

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

/-- A count prime remains Gaussian prime exactly when it has no
    representation as a sum of two signed squares. -/
theorem count_prime_stays_gaussian (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : CountPrime Q e o p) : PrimeEquation Q e o i p ↔ ¬ SignedSquares Q e o p := by
  constructor
  · intro prime sq
    obtain ⟨x,y,hx,hy,nx,ny,xy⟩ := (count_prime_squares w hi hp).mpr sq
    exact (((prime_iff_atom w hi).mp prime).2.2.2 x y hx hy xy).elim nx ny
  intro no
  apply (prime_iff_atom w hi).mpr
  refine ⟨gaussian_real w hi (.inl hp.1),hp.2.1,?_,?_⟩
  · intro unit
    obtain ⟨u,pu,prod⟩ := unit_norm w hi unit
    have pp := am_move w prod am_refl (am_star_congr w pu (rc_self w hp.1) am_refl) am_refl
    exact hp.2.2.1 (factor_one w hp.1 hp.1 pp).1
  intro x y hx hy xy
  rcases unit_cases w hi hx with ux|nx
  · exact .inl ux
  rcases unit_cases w hi hy with uy|ny
  · exact .inr uy
  exact (no ((count_prime_squares w hi hp).mp ⟨x,y,hx,hy,nx,ny,xy⟩)).elim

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

#print axioms GaussianSplit
#print axioms SignedSquares
#print axioms row_norm_transport
#print axioms gaussian_norm_squares
#print axioms count_prime_norm
#print axioms count_prime_square_pair
#print axioms count_prime_factor_norms
#print axioms gaussian_split_norm
#print axioms count_prime_squares
#print axioms count_prime_stays_gaussian
#print axioms count_prime_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
