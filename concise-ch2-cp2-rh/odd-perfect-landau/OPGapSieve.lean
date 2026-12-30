import OPGapEven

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

/-- Cover both ends of a factorization. A prime above m but at
    most x leaves a square reading among the first k offsets. -/
theorem op_gap_sieve (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hm : rc_count Q e o m) (hr : rc_count Q e o r) (mr : IntrinsicSum Q m r x)
    (rr : am_mul Q e o r r h) (he : IntrinsicSum Q h e i) (hk : rc_count Q e o k)
    (ke : IntrinsicSum Q k e l) (ll : IntrinsicSum Q l l j) (mj : am_mul Q e o m j v)
    (small : Within Q e o i v) (dx : CountDvd Q e o d x)
    (nx : ¬ SameRow Q x o) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (du : IntrinsicSum Q x x u) :
    CountPrime Q e o b ↔
      (∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b) ∧
      ∀ t z, rc_count Q e o t → Within Q e o t k → IntrinsicSum Q u t z →
        ¬ ∃ y c s n g, rc_count Q e o y ∧ am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧
          am_mul Q e o t z s ∧ IntrinsicSum Q x t n ∧ IntrinsicSum Q y e g ∧
          Smaller Q e o g n := by
  have hx := count_add w hm hr mr
  constructor
  · intro prime
    refine ⟨fun p hp pm => (op_sieve w hx nx xx ae).mp prime p hp
      (within_trans w pm ⟨r,hr,mr⟩),?_⟩
    rintro t z ht _ ut ⟨y,c,s,n,g,hy,yy,ce,tz,xt,ye,gn⟩
    exact op_gap_split w hx xx ae du ht ut hy yy ce tz xt ye gn prime
  rintro ⟨clear,miss⟩
  apply (op_sieve w hx nx xx ae).mpr
  intro p hp px pb
  have mp := (op_bound w hp.1 hm).resolve_left (fun pm => clear p hp pm pb)
  obtain ⟨q,hq,pq⟩ := pb
  obtain ⟨g,f',hg,_,_,_,⟨y,c,s,hy,py,yy,ce,pg⟩,_⟩ :=
    op_factor_gap w hx hp.1 hp.2.1 hq px xx ae pq du
  obtain ⟨t,ht,tt⟩ := op_gap_even w two hx dx xx ae hp.1 ⟨q,hq,pq⟩ hy py yy ce hg pg
  have tk := op_gap_limit w hm hr mr rr he hk ke ll mj small hp.1 mp hy py yy ce ht tt pg
  obtain ⟨z,ut⟩ := (an_group w).reversible.toProbeSum.total u t
  obtain ⟨i',hi',ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i' o := fun io => hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  exact miss t z ht tk ut (op_gap_witness w hx hp.1 hy py du yy ce pg ht tt ut
    ⟨i',hi',ni,an_swap w ie⟩)

#print axioms op_gap_sieve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
