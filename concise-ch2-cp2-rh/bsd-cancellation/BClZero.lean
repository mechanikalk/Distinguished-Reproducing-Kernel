import BClZeroCircle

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

/-- A whole row whose multiple fits strictly below the multiplier
    must itself be zero, for either sign. -/
theorem bcl_short (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (vd : Smaller Q e o v d)
    (ha : Whole Q e o a) (da : am_mul Q e o d a z)
    (cost : Box Q e o z v) : SameRow Q a o := by
  have force {x y : X} (hx : rc_count Q e o x) (dx : am_mul Q e o d x y)
      (bound : Box Q e o y v) : SameRow Q x o := by
    rcases hs_row_cases w x o with xo|nx
    · exact xo
    have ex := divisor_within w (count_one w) nx ⟨x,hx,am_one_left⟩
    have dy := be_mono w hd ex (am_one_right w (cd_axis w hd)) dx
    exact (read_no_back w vd (within_trans w dy (bk_upper w bound))).elim
  rcases ha with ha|⟨x,hx,xa⟩
  · exact force ha da cost
  obtain ⟨y,_,dx⟩ := cd_mul w hd hx
  have zy := ag_distrib w (an_swap w xa) da dx (am_zero_right w (cd_axis w hd))
  have xo := force hx dx (be_neg w zy cost)
  exact (rc_add_zero w xo).mp (an_swap w xa)

/-- At zero constant term the reflected overlap costs at most one.
    The very same affine grid defining the trace therefore forces
    four times the trace into the box of radius three. -/
theorem bcl_zero (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (bz : SameRow Q B o) (hp : CountPrime Q e o p)
    (keep : ¬ CountDvd Q e o p h) (no : ¬ TurnRoot Q e o p)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (four : IntrinsicSum Q v e d) (fp : BUCoeff Q e o A B h p a) :
    SameRow Q a o := by
  have hv := rc_succ (rc_succ (count_one w) two) three
  have hd := rc_succ hv four
  have BB : IntrinsicSum Q B B o := (rc_add_zero w bz).mpr bz
  obtain ⟨ha,m,c,_,sq,scan,ca⟩ := bcv_trace w hA hB hh hp keep fp
  obtain ⟨j,_,circle⟩ := bcv_circle_read w hp (whole_add w hB hB BB)
    (count_mul w hp.1 hp.1 sq)
  have cost := bcv_shared w hA hB hp BB two three sq scan circle
  obtain ⟨z,da,_⟩ := am_total w (cd_axis w hd) a
  obtain ⟨y,_,vj⟩ := cd_mul w hv (count_read_counts w circle).2.1
  have yv := be_mono w hv (bcl_circle w hp no sq circle) vj (am_one_right w (cd_axis w hv))
  have bound := bcv_mirror_signs w hp.1 ha two three ca cost (az_rotate w three two four) da vj
  exact bcl_short w hd ⟨e,count_one w,am_one_live w,four⟩ ha da (be_extent w yv bound)

/-- For every additional positive support choose a prime missing it
    and the original mask. The retained prime coefficient is zero. -/
theorem bcl_blank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (bz : SameRow Q B o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
      BUCoeff Q e o A B h p o := by
  obtain ⟨hh,⟨u,two,_,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,three⟩ := plus u e
  obtain ⟨d,four⟩ := plus v e
  obtain ⟨m,hm,th⟩ := cd_mul w ht hh
  obtain ⟨p,hp,pm,no⟩ := bcl_inert w two three four hm (aq_live w th nt nh)
  have keep : ¬ CountDvd Q e o p h :=
    fun ph => pm (cd_trans w ph ⟨t,ht,aq_comm w th (cd_axis w hh)⟩)
  obtain ⟨a,fp⟩ := (bu_reading w hA hB mask).1.1 p hp.1 hp.2.1
  have ao := bcl_zero w hA hB hh bz hp keep no two three four fp
  exact ⟨p,hp,fun pt => pm (cd_trans w pt ⟨h,hh,th⟩),keep,bu_move w fp am_refl ao⟩

#print axioms bcl_short
#print axioms bcl_zero
#print axioms bcl_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
