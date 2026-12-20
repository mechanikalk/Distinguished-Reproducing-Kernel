import OPDoubleTurn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- For j = i+(i+1), put z = s^(i+1). The two geometric
    identities compare z and z². The factor z+1 therefore takes
    the shorter reading to the longer one. -/
theorem op_double_special_product (w : rw_marked Q e o f M D P)
    (hs : CountPrime Q e o s) (shortPow : rpow_at Q e o s i x)
    (shortRead : DivisorRead Q e o x h u) (longPow : rpow_at Q e o s j y)
    (longRead : DivisorRead Q e o y c b) (it : IntrinsicSum Q i e t)
    (ij : IntrinsicSum Q i t j) (sx : am_mul Q e o s x z)
    (ze : IntrinsicSum Q z e g) : am_mul Q e o u g b := by
  have law := an_group w
  obtain ⟨r,hr,re⟩ := (rc_cases hs.1).resolve_left hs.2.1
  have nr : ¬ SameRow Q r o := fun ro =>
    hs.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  obtain ⟨hx,_,hu⟩ := count_read_counts w shortRead.2
  obtain ⟨hy,_,hb⟩ := count_read_counts w longRead.2
  have hz := count_mul w hs.1 hx sx
  have hg := rc_succ hz ze
  obtain ⟨a,ha,ru⟩ := cd_mul w hr hu
  obtain ⟨m,_,rb⟩ := cd_mul w hr hb
  obtain ⟨n,_,sy⟩ := cd_mul w hs.1 hy
  have ae := op_geometric w hs shortPow shortRead re sx ru
  have me := op_geometric w hs longPow longRead re sy rb
  have xz := (rpow_add_iff w shortPow (rpow_succ shortPow it sx) ij).mp longPow
  have zz := am_compose w sx xz sy
  obtain ⟨l,_,az⟩ := cd_mul w ha hz
  obtain ⟨v,_,ag⟩ := cd_mul w ha hg
  have la := ag_distrib w ze az (am_one_right w (cd_axis w ha)) ag
  have lz := ad_right w law ae az am_one_left zz
  have vm := rc_injective w (bezout_translate w ae la lz) me am_refl
  obtain ⟨q,_,ug⟩ := cd_mul w hu hg
  have qb := (am_cancel w nr (op_reassociate w ru ug ag) rb).mpr vm
  exact am_move w ug am_refl am_refl qb

/-- Every divisor of twice a power of p other than one and two
    must contain p. Removing the p-chain leaves just two. -/
theorem op_double_special_hit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p)
    (free : ¬ CountDvd Q e o p d) (pk : rpow_at Q e o p k a)
    (aa : IntrinsicSum Q a a n) (hx : rc_count Q e o x)
    (xe : ¬ SameRow Q x e) (xd : ¬ SameRow Q x d) (xn : CountDvd Q e o x n) :
    CountDvd Q e o p x := by
  apply (cd_decide w hp.1 hx).resolve_right
  intro miss
  have hd := rc_succ (count_one w) two
  have ad := aq_comm w ((ri_double w two).mpr aa)
    (cd_axis w (tally_input w ((multiplicity_power w hp pk p).1 am_refl)).1)
  obtain ⟨y,hy,xy⟩ := (op_base_hits w hp pk hd free ad hx).mp ⟨xn,miss⟩
  have ye := (factor_two w hx hy two xy).resolve_left xe
  exact xd (am_rev (am_congr w xy (am_one_right w (cd_axis w hx)) am_refl ye))

#print axioms op_double_special_product
#print axioms op_double_special_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
