import OPSevenSplit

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

/-- In a sevenfold complementary reading the full power
    of seven is nontrivial and its sum divides A. The pure
    reading excludes both three and five as bases of A. -/
theorem op_seven_base {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d F)
    (six : IntrinsicSum Q t t i) (seven : IntrinsicSum Q t l S)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (second : DivisorRead Q e o x j u)
    (ox : ¬ CountDvd Q e o d x) (sx : CountDvd Q e o S x) (sa : am_mul Q e o S a u) :
    Within Q e o S r := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hs := op_seven_prime w two three four seven
  have ha := op_period_power_count w hr.1 pow
  obtain ⟨n,y,m,h,b,c,z,_,_,ym,free,scan,rest,sb,bz⟩ := op_split_read w hs second
  obtain ⟨hy,_,hb⟩ := count_read_counts w scan.2
  obtain ⟨hm,_,hz⟩ := count_read_counts w rest.2
  have sy := (count_euclid w hs hy hm ym sx).resolve_right free
  have ne : ¬ SameRow Q y e := by
    intro ye
    obtain ⟨v,hv,sv⟩ := cd_move w sy am_refl ye
    exact hs.2.2.1 (factor_one w hs.1 hv sv).1
  have oy : ¬ CountDvd Q e o d y := fun dy => ox (cd_trans w dy ⟨m,hm,ym⟩)
  have ba := op_peel w hs ha sa hb sb ⟨z,hz,bz⟩
  obtain ⟨g,rg⟩ := op_repeated_power w hr pow hb ba
  obtain ⟨nt,ng⟩ := op_donor_small w two three four (bezout_translate w two four five) hr rg scan oy ne
  have is' := bezout_translate w four six seven
  have td := five
  obtain ⟨b',hb,gb⟩ := (op_odd_prime_gap w two three td hr odd).2.resolve_left nt
  have nb : ¬ SameRow Q b' o := fun bo => ng (am_rev ((rc_add_zero w bo).mp gb))
  obtain ⟨c,hc,ce⟩ := (rc_cases hb).resolve_left nb
  have ge := bezout_translate w three td six
  have ic := bezout_translate w (an_swap w ce) ge gb
  have nc : ¬ SameRow Q c o := by
    intro co
    exact odd ⟨t,ht,am_move w ((ri_double w two).mpr six) am_refl am_refl ((rc_add_zero w co).mp ic)⟩
  obtain ⟨v,hv,ve⟩ := (rc_cases hc).resolve_left nc
  exact ⟨v,hv,bezout_translate w (an_swap w ve) is' ic⟩

#print axioms op_seven_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
