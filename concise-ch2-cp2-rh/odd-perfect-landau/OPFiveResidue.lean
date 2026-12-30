import OPMirrorPairGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Remove one unit from both readings. The gap stays a multiple
    of the modulus in either order. -/
theorem op_residue_back (w : rw_marked Q e o f M D P) (hq : rc_count Q e o q)
    (nq : ¬ SameRow Q q o) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xe : IntrinsicSum Q x e a) (ye : IntrinsicSum Q y e b)
    (ab : CongruentCount Q e o q a b) : CongruentCount Q e o q x y := by
  rcases rc_distance w hx hy with ⟨v,hv,xv|yv⟩
  · obtain ⟨k,hk,qk⟩ := residue_gap_dvd w hq hv
      (bezout_translate w xv (an_swap w xe) (an_swap w ye)) ab
    exact residue_add_multiple w hx hq nq hk qk xv
  obtain ⟨k,hk,qk⟩ := residue_gap_dvd w hq hv
    (bezout_translate w yv (an_swap w ye) (an_swap w xe)) (residue_symm ab)
  exact residue_symm (residue_add_multiple w hy hq nq hk qk yv)

/-- Remove each possible unit step from the remainder bound at five. -/
theorem op_five_residue (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hx : rc_count Q e o x) :
    CountDvd Q e o q x ∨ CongruentCount Q e o q x e ∨ CongruentCount Q e o q x d ∨
      CongruentCount Q e o q x t ∨ CongruentCount Q e o q x l := by
  have hq := op_five_prime w two three four five
  obtain ⟨i,r,hi,hr,⟨v,hv,nv,rv⟩,m,qi,mr⟩ := residue_exists w hx hq.1 hq.2.1
  have xr := residue_symm (residue_add_multiple w hr hq.1 hq.2.1 hi qi (an_swap w mr))
  have move : ∀ y, SameRow Q r y → CongruentCount Q e o q x y :=
    fun _ ry => residue_trans w hq.1 xr (residue_of_row w hq.1 hq.2.1 hr ry)
  obtain ⟨g,hg,gv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨u,rg⟩ := (an_group w).reversible.toProbeSum.total r g
  have ul := rc_injective w ((rc_add_step w gv rg).mp rv) five am_refl
  have rl : Within Q e o r l := ⟨g,hg,(ag_rows w am_refl am_refl ul).mp rg⟩
  rcases odd_upper w four rl with rt|eq
  · rcases odd_upper w three rt with rd|eq
    · rcases odd_upper w two rd with ⟨y,hy,ry⟩|eq
      · rcases count_partition w hr hy ry with ⟨ro,_⟩|⟨re,_⟩
        · exact .inl (residue_zero_dvd w hq.1 (move o ro))
        exact .inr (.inl (move e re))
      exact .inr (.inr (.inl (move d eq)))
    exact .inr (.inr (.inr (.inl (move t eq))))
  exact .inr (.inr (.inr (.inr (move l eq))))

/-- Squaring identifies the classes one and four, and two and three. -/
theorem op_five_square (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) :
    CountDvd Q e o q a ∨ CongruentCount Q e o q a e ∨ CongruentCount Q e o q a l := by
  have hq := op_five_prime w two three four five
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  rcases op_five_residue w two three four five hx with qx|xe|xd|xt|xl
  · exact .inl (cd_trans w qx ⟨x,hx,xx⟩)
  · exact .inr (.inl (residue_mul w hq.1 hq.2.1 xe xe xx am_one_left))
  · exact .inr (.inr (residue_mul w hq.1 hq.2.1 xd xd xx (op_four w two three four)))
  · obtain ⟨m,_,dt⟩ := cd_mul w hd ht
    obtain ⟨n,_,tt⟩ := cd_mul w ht ht
    have six := ad_right w (an_group w) two am_one_left am_one_left dt
    have qe := bezout_translate w three (az_rotate w four two five) six
    have ql := az_rotate w qe (an_swap w four) (ad_right w (an_group w) three dt am_one_left tt)
    have ln := residue_add_multiple w (rc_succ ht four) hq.1 hq.2.1 (count_one w)
      (am_one_right w (cd_axis w hq.1)) (an_swap w ql)
    exact .inr (.inr (residue_trans w hq.1 (residue_mul w hq.1 hq.2.1 xt xt xx tt)
      (residue_symm ln)))
  obtain ⟨u,xu⟩ := (an_group w).reversible.toProbeSum.total x e
  have uq := residue_add_right w hq.1 hq.2.1 xl (count_one w) xu five
  have qu := residue_dvd_transport w hq.1 (residue_symm uq) (cd_self w hq.1)
  exact .inr (.inl (op_negate_mul w hq hx hx xu xu qu qu xx))

/-- In the fourth class, twice p minus one would be in the second
    class. No square has that residue. -/
theorem op_five_no_square (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (pl : CongruentCount Q e o q p l) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (pp : IntrinsicSum Q p p b) :
    False := by
  have hq := op_five_prime w two three four five
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  obtain ⟨u,ll⟩ := (an_group w).reversible.toProbeSum.total l l
  have tq := az_rotate w four (an_swap w five) ll
  have tu := residue_add_multiple w ht hq.1 hq.2.1 one (am_one_right w (cd_axis w hq.1)) tq
  have bt := residue_trans w hq.1 (residue_add w hq.1 hq.2.1 pl pl pp ll) (residue_symm tu)
  have ad := op_residue_back w hq.1 hq.2.1 (count_mul w hx hx xx) hd ae three bt
  have miss : ¬ CountDvd Q e o q d := fun qd => read_no_back w
    ⟨t,ht,roc_live w hd three,az_rotate w (az_rotate w three two four) three five⟩
    (divisor_within w hq.1 (roc_live w one two) qd)
  rcases op_five_square w two three four five hx xx with qa|ae'|al
  · exact miss (residue_dvd_transport w hq.1 ad qa)
  · obtain ⟨k,hk,qk⟩ := residue_gap_dvd w hq.1 one two
      (residue_trans w hq.1 (residue_symm ae') ad)
    exact hq.2.2.1 (factor_one w hq.1 hk qk).1
  exact miss (residue_gap_dvd w hq.1 hd (az_rotate w three two four)
    (residue_trans w hq.1 (residue_symm ad) al))

/-- The predecessor of a product of consecutive counts has class one,
    four or zero. Only the second class of the input supplies five. -/
theorem op_five_value (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e q)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e y) (xy : am_mul Q e o x y z)
    (hs : rc_count Q e o s) (se : IntrinsicSum Q s e z) :
    (CongruentCount Q e o q s e ∨ CongruentCount Q e o q s l ∨ CountDvd Q e o q s) ∧
      (CountDvd Q e o q s → CongruentCount Q e o q x d) := by
  have hq := op_five_prime w two three four five
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hy := rc_succ hx xe
  have oneCase : CongruentCount Q e o q z d →
      CongruentCount Q e o q s e ∧ ¬ CountDvd Q e o q s := by
    intro zd
    have same := op_residue_back w hq.1 hq.2.1 hs one se two zd
    refine ⟨same,?_⟩
    intro qs
    obtain ⟨k,hk,qk⟩ := residue_dvd_transport w hq.1 same qs
    exact hq.2.2.1 (factor_one w hq.1 hk qk).1
  have fourCase : CountDvd Q e o q z →
      CongruentCount Q e o q s l ∧ ¬ CountDvd Q e o q s := by
    rintro ⟨k,hk,qk⟩
    obtain ⟨u,sq⟩ := (an_group w).reversible.toProbeSum.total s q
    have zl := bezout_translate w (an_swap w five) se sq
    have su := residue_add_multiple w hs hq.1 hq.2.1 one (am_one_right w (cd_axis w hq.1)) sq
    have lu := residue_add_multiple w hl hq.1 hq.2.1 hk qk (an_swap w zl)
    refine ⟨residue_trans w hq.1 su (residue_symm lu),?_⟩
    intro qs
    obtain ⟨v,hv,qv⟩ := cd_diff w hq.1 one qs ⟨k,hk,qk⟩ se
    exact hq.2.2.1 (factor_one w hq.1 hv qv).1
  obtain ⟨m,_,dt⟩ := cd_mul w hd ht
  have six := ad_right w (an_group w) two am_one_left am_one_left dt
  have qe := bezout_translate w three (az_rotate w four two five) six
  have em := residue_add_multiple w one hq.1 hq.2.1 one
    (am_one_right w (cd_axis w hq.1)) (an_swap w qe)
  rcases op_five_residue w two three four five hx with qx|xe'|xd|xt|xl
  · obtain ⟨sl,miss⟩ := fourCase (cd_trans w qx ⟨y,hy,xy⟩)
    exact ⟨.inr (.inl sl),fun qs => (miss qs).elim⟩
  · have yd := residue_add_right w hq.1 hq.2.1 xe' one xe two
    obtain ⟨same,miss⟩ := oneCase (residue_mul w hq.1 hq.2.1 xe' yd xy am_one_left)
    exact ⟨.inl same,fun qs => (miss qs).elim⟩
  · have yt := residue_add_right w hq.1 hq.2.1 xd one xe three
    have ez := residue_trans w hq.1 em (residue_symm (residue_mul w hq.1 hq.2.1 xd yt xy dt))
    exact ⟨.inr (.inr (residue_gap_dvd w hq.1 hs (an_swap w se) ez)),fun _ => xd⟩
  · have yl := residue_add_right w hq.1 hq.2.1 xt one xe four
    obtain ⟨n,_,lt⟩ := cd_mul w hl ht
    have mm := ad_right w (an_group w) (az_rotate w three two four) dt dt lt
    have zn := residue_mul w hq.1 hq.2.1 xt yl xy (aq_comm w lt (cd_axis w ht))
    have dn := residue_add w hq.1 hq.2.1 em em two mm
    obtain ⟨same,miss⟩ := oneCase (residue_trans w hq.1 zn (residue_symm dn))
    exact ⟨.inl same,fun qs => (miss qs).elim⟩
  have yq := residue_add_right w hq.1 hq.2.1 xl one xe five
  have qy := residue_dvd_transport w hq.1 (residue_symm yq) (cd_self w hq.1)
  obtain ⟨sl,miss⟩ := fourCase (cd_trans w qy ⟨x,hx,aq_comm w xy (cd_axis w hy)⟩)
  exact ⟨.inr (.inl sl),fun qs => (miss qs).elim⟩

#print axioms op_residue_back
#print axioms op_five_residue
#print axioms op_five_square
#print axioms op_five_no_square
#print axioms op_five_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
