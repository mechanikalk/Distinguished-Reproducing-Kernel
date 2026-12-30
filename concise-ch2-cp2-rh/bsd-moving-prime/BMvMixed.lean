import BMvNear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A fixed allowance covers the early totals. If the prime pays
    for that allowance, both strides can use the same linear cutoff.
    For smaller primes the cutoff already reaches the two-stride
    threshold, so the second stride needs no extra allowance. -/
theorem bmv_mixed (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (old : BEAfter Q e o F k r) (hs : rc_count Q e o s) :
    ∃ b, rc_count Q e o b ∧ ∀ p n j l y z, CountPrime Q e o p → rc_count Q e o n →
      ¬ SameRow Q n o → am_mul Q e o p k j → am_mul Q e o p j l →
      (∀ c, am_mul Q e o p b c → Within Q e o c n) →
      BKAt Q e o F n p y → BKAt Q e o (BKStride Q e o F p) n p z →
      BEBox Q e o j r n y ∧ ∃ a d u, rc_count Q e o a ∧ am_mul Q e o s a d ∧
        Within Q e o d p ∧ IntrinsicSum Q a r u ∧ BEBox Q e o l u n z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨g,hg,both⟩ := bmv_pair w data hk hr old
  obtain ⟨h,hh,one⟩ := bmv_near w data hk hr old
  obtain ⟨m,hm,tail⟩ := old
  obtain ⟨A,hA,early⟩ := be_prefix w data hk hm
  obtain ⟨v,hv,sA⟩ := cd_mul w hs hA
  obtain ⟨t,ht,vg⟩ := cd_mul w hv hg
  obtain ⟨b,ht'⟩ := plus h t
  have hb := count_add w hh ht ht'
  refine ⟨b,hb,?_⟩
  intro p n j l y z hp hn nn pk pj late first last
  obtain ⟨c,_,pb⟩ := cd_mul w hp.1 hb
  have cn := late c pb
  obtain ⟨i,hi,pv|vp⟩ := rc_distance w hp.1 hv
  · have enough : ∀ d q, am_mul Q e o p g d → am_mul Q e o p d q → Within Q e o q n := by
      intro d q pg pd
      have dt := be_mono w hg ⟨i,hi,pv⟩ (aq_comm w pg (cd_axis w hg))
        (aq_comm w vg (cd_axis w hg))
      have db := within_trans w dt ⟨h,hh,an_swap w ht'⟩
      exact within_trans w (be_mono w hp.1 db pd pb) cn
    have pair := both p n j l y z hp hn nn pk pj enough first last
    have zero := grp.reversible.toProbeSum.zero (ra_origin w)
    exact ⟨pair.1,o,o,r,rc_null am_refl,am_zero_right w (cd_axis w hs),
      ⟨p,hp.1,(zero p).1⟩,(zero r).1,pair.2⟩
  have left := one p n j y hp hn nn pk (fun _ ph =>
    within_trans w (be_mono w hp.1 ⟨t,ht,ht'⟩ ph pb) cn) first
  obtain ⟨u,Ar⟩ := plus A r
  have hu := count_add w hA hr Ar
  refine ⟨left,A,v,u,hA,sA,⟨i,hi,vp⟩,Ar,?_⟩
  refine (be_short w data hp.1 hp.2.1 hp.2.2.1 hk hu pk pj hn nn ?_ first last).2
  intro d x hd _ read
  rcases hs_row_cases w d o with do'|nd
  · exact be_blank w hk hu do' read
  obtain ⟨q,hq,dm|md⟩ := rc_distance w hd hm
  · exact be_more w hd ⟨r,hr,Ar⟩ (early d x hd nd ⟨q,hq,dm⟩ read)
  exact be_more w hd ⟨A,hA,an_swap w Ar⟩ (tail d x hd nd ⟨q,hq,md⟩ read)

#print axioms bmv_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
