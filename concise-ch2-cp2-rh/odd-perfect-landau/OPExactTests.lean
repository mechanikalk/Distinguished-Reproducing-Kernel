import OPExactFree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- A cofactor missing every prime through m leaves all divisibility
    tests through m unchanged. Even the zero test is included, since
    both the original reading and its enlarged reading are positive. -/
theorem op_exact_tests (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gt : am_mul Q e o g t q) (_hm : rc_count Q e o m)
    (miss : ∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p t)
    (hi : rc_count Q e o i) (im : Within Q e o i m) :
    CountDvd Q e o i q ↔ CountDvd Q e o i g := by
  refine ⟨?_,fun ig => cd_trans w ig ⟨t,ht,gt⟩⟩
  intro iq
  have ni : ¬ SameRow Q i o := by
    obtain ⟨_,_,ik⟩ := iq
    exact fun io => aq_live w gt ng nt ((am_zero w ik).mpr (.inl io))
  have cop : CountCoprime Q e o t i := by
    intro a ha at' ai
    refine (hs_row_cases w a e).resolve_right fun ne => ?_
    have na : ¬ SameRow Q a o := by
      obtain ⟨_,_,ak⟩ := ai
      exact fun ao => ni ((am_zero w ak).mpr (.inl ao))
    obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ne
    have pi := cd_trans w pa ai
    exact miss p hp (within_trans w (divisor_within w hp.1 ni pi) im) (cd_trans w pa at')
  have tg := aq_comm w gt (cd_axis w ht)
  obtain ⟨v,_,ti⟩ := cd_mul w ht hi
  exact op_unscale w nt hi ti tg (crt_product_dvd w ht hi ti cop ⟨g,hg,tg⟩ iq)

/-- For a positive test input, every common divisor lies in the
    tested interval. The recovered gcd for the enlarged reading
    therefore agrees by rows with c, including after scaling. -/
theorem op_exact_gcd (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (gt : am_mul Q e o g t q) (hm : rc_count Q e o m)
    (miss : ∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p t)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (im : Within Q e o i m)
    (hc : rc_count Q e o c) (gcd : CountGCD Q e o i g c) : CountGCD Q e o i q c := by
  obtain ⟨d,other⟩ := count_gcd w hi (count_mul w hg ht gt)
  have dm := within_trans w (divisor_within w other.1 ni other.2.1) im
  have dg := (op_exact_tests w hg ng ht nt gt hm miss other.1 dm).mp other.2.2.1
  have cq := cd_trans w gcd.2.2.1 (show CountDvd Q e o g q from ⟨t,ht,gt⟩)
  have eq := cd_antisymm w (count_greatest w other hc gcd.2.1 cq)
    (count_greatest w gcd other.1 other.2.1 dg)
  refine ⟨hc,gcd.2.1,cq,?_⟩
  intro a k x y z ha hk ki kq kc ax ay
  exact other.2.2.2 a k x y z ha hk ki kq (am_move w kc am_refl eq am_refl) ax ay

#print axioms op_exact_tests
#print axioms op_exact_gcd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
