import OPGapBefore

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

/-- The longer interval uses the earlier norms and one square test. -/
theorem op_ten_window (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e g) (ten : IntrinsicSum Q g g k)
    (hm : rc_count Q e o m) (hu : rc_count Q e o u)
    (uu : am_mul Q e o u u h) (gm : am_mul Q e o k m i) (hg : Within Q e o h i)
    (ug : IntrinsicSum Q u g c) (cs : IntrinsicSum Q c e s)
    (mu : IntrinsicSum Q m s v) (au : IntrinsicSum Q v s z) (mm : IntrinsicSum Q m m j)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (big : Smaller Q e o d x) (mx : Smaller Q e o m x)
    (xb : Within Q e o x z) (xj : Within Q e o x j)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b) (xd : IntrinsicSum Q x x r) :
    CountPrime Q e o b ↔
      (¬ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y r) ∧
      ∀ y c s, rc_count Q e o y → CountDvd Q e o d y → Within Q e o y m →
        am_mul Q e o y y c → IntrinsicSum Q c e s → CountCoprime Q e o b s := by
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w mx
    ⟨m,hm,(ag_rows w (am_rev xo) am_refl am_refl).mp
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) m).1⟩
  constructor
  · intro prime
    constructor
    · rintro ⟨y,hy,yy⟩
      exact op_double_square w two hx big xx ae prime xd hy yy
    intro y c s hy dy ym yy ce
    have yx := (op_bound w hx hy).resolve_left (fun xy => read_no_back w mx (within_trans w xy ym))
    exact (op_history w two hx nx dx xx ae).mp prime y c s hy dy yx yy ce
  rintro ⟨miss,clear⟩
  apply (op_sieve w hx nx xx ae).mpr
  intro p hp px pb
  have hd := rc_succ (count_one w) two
  have odd : ¬ CountDvd Q e o d p := by
    intro dp
    obtain ⟨y,hy,dy⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
      (cd_trans w dp pb) ae
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd hy dy).1)
  have mp : Smaller Q e o m p := by
    apply (op_bound w hp.1 hm).resolve_left
    intro pm
    obtain ⟨y,c,s,hy,_,dy,⟨q,hq,_,yq⟩,yy,ce,ps⟩ :=
      op_even_root w two hp odd ⟨x,a,b,hx,xx,ae,pb⟩
    have ym := within_trans w (show Within Q e o y p from ⟨q,hq,yq⟩) pm
    exact hp.2.2.1 (clear y c s hy dy ym yy ce p hp.1 pb ps)
  have hg' := rc_succ (rc_succ (rc_succ hd three) four) five
  have hk := count_add w hg' hg' ten
  have hc := count_add w hu hg' ug
  obtain ⟨y,a',b',hy,py,oy,yy,ae',ps,yc,j',my,jp⟩ :=
    op_gap_before w two hm cs hc mu au mm hx dx xb xj xx ae hp odd mp px pb clear
  have hj := count_add w hm hy my
  obtain ⟨i',_,kj⟩ := cd_mul w hk hj
  have ai := op_gap_square w hg' ten hm hu hy uu gm hg ug yc yy my kj
  obtain ⟨v',hv',_,vv⟩ :=
    op_gap_ten w two three four five ten hj kj ai hy hp jp yy ae' ps oy odd py xd
  exact miss ⟨v',hv',vv⟩

#print axioms op_ten_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
