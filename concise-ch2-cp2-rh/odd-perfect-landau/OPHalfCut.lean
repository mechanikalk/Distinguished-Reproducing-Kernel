import OPGapCounter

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

/-- Use the quotient of m by two. Its next double exceeds m,
    hence m times that double covers m² + 1. -/
theorem op_half_cut (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mm : am_mul Q e o m m a) (ae : IntrinsicSum Q a e b) :
    ∃ k l j v, rc_count Q e o k ∧ IntrinsicSum Q k e l ∧ IntrinsicSum Q l l j ∧
      am_mul Q e o m j v ∧ Within Q e o b v ∧
      ∀ t, Within Q e o t k → ∃ h, IntrinsicSum Q t t h ∧ Within Q e o h m := by
  have one := count_one w
  have hd := rc_succ one two
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,r,hk,hr,⟨y,hy,ny,ry⟩,p,dk,pr⟩ := residue_exists w hm hd (roc_live w one two)
  have kk := (ri_double w two).mp dk
  obtain ⟨l,ke⟩ := plus k e
  obtain ⟨j,ll⟩ := plus l l
  have pd := raq_medial w ke ke kk two ll
  have my := bezout_translate w ry pr pd
  obtain ⟨i,hi,mi⟩ := cd_mul w hm hy
  obtain ⟨v,_,mj⟩ := cd_mul w hm (count_add w hm hy my)
  have ai := ag_distrib w my mm mi mj
  obtain ⟨g,hg,ge⟩ := (rc_cases hi).resolve_left (aq_live w mi nm ny)
  have bv := (op_shift w ae ai).mpr ⟨g,hg,an_swap w ge⟩
  refine ⟨k,l,j,v,hk,ke,ll,mj,bv,?_⟩
  rintro t ⟨c,hc,tc⟩
  obtain ⟨h,tt⟩ := plus t t
  obtain ⟨z,cc⟩ := plus c c
  exact ⟨h,tt,within_trans w ⟨z,count_add w hc hc cc,raq_medial w tc tc tt cc kk⟩ ⟨r,hr,pr⟩⟩

/-- At x = 2m compare the same oriented divisor over m steps and
    square readings at offsets whose doubles fit within m. -/
theorem op_half_column (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hi : Turn Q e o i) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mx : IntrinsicSum Q m m x) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (xu : IntrinsicSum Q x x u) (xi : IntrinsicSum Q x i z) :
    CountPrime Q e o b ↔
      OPSeparate Q e o i x z m ∧
      ∀ t h y, rc_count Q e o t → IntrinsicSum Q t t h → Within Q e o h m →
        IntrinsicSum Q u t y →
        ¬ ∃ r c s n g, rc_count Q e o r ∧ am_mul Q e o r r c ∧ IntrinsicSum Q c e s ∧
          am_mul Q e o t y s ∧ IntrinsicSum Q x t n ∧ IntrinsicSum Q r e g ∧
          Smaller Q e o g n := by
  have hx := count_add w hm hm mx
  have nx : ¬ SameRow Q x o := fun xo => nm
    (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hm)
      ((ag_rows w am_refl am_refl xo).mp mx)).1
  have sep := op_window w hi hx xx ae xi (show Within Q e o m x from ⟨m,hm,mx⟩)
  constructor
  · intro prime
    refine ⟨sep.mpr (fun p hp pm => (op_sieve w hx nx xx ae).mp prime p hp
      (within_trans w pm ⟨m,hm,mx⟩)),?_⟩
    rintro t h y ht _ _ uy ⟨r,c,s,n,g,hr,rr,ce,ty,xn,rg,gn⟩
    exact op_gap_split w hx xx ae xu ht uy hr rr ce ty xn rg gn prime
  rintro ⟨clear,miss⟩
  obtain ⟨f',_,mm⟩ := cd_mul w hm hm
  obtain ⟨p,fe⟩ := (an_group w).reversible.toProbeSum.total f' e
  obtain ⟨k,l,j,v,hk,ke,ll,mj,pv,cut⟩ := op_half_cut w two hm nm mm fe
  apply (op_gap_sieve w two hm hm mx mm fe hk ke ll mj pv ⟨m,hm,(ri_double w two).mpr mx⟩
    nx xx ae xu).mpr
  refine ⟨sep.mp clear,?_⟩
  intro t y ht tk uy
  obtain ⟨h,tt,hm'⟩ := cut t tk
  exact miss t h y ht tt hm' uy

#print axioms op_half_cut
#print axioms op_half_column
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
