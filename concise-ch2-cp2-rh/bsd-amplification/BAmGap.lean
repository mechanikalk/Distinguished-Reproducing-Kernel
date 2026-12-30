import BOrReturn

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

/-- A prime missing a product is coprime to it. -/
theorem bam_coprime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (miss : ¬ CountDvd Q e o p m) :
    CountCoprime Q e o m p := by
  rintro a ha ad ⟨b,hb,ab⟩
  rcases hp.2.2.2 a b ha hb ab with ae|be
  · exact ae
  have ap := am_congr w (am_one_right w (cd_axis w ha)) ab am_refl (am_rev be)
  exact (miss (cd_move w ad ap am_refl)).elim

/-- If the two prime readings agree on a signed difference, each
    prime divides the same nonnegative magnitude of that difference. -/
theorem bam_gap (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (ua : SameRow Q u a ∨ IntrinsicSum Q a u o) (null : BVNull Q e o p u) :
    CountDvd Q e o p a := by
  have na : BVNull Q e o p a := by
    rcases ua with eq|au
    · exact bv_blank w ⟨u,an_swap w ((rc_add_zero w am_refl).mpr eq),null⟩
    exact bv_null_diff w hp null (bv_blank w (bv_equal w hp am_refl)) (an_swap w au)
  exact bp_even_count w hp ha ((bcv_null w hp (.inl ha)).mp na)

/-- A fixed ordinate cannot have representative c at both q and
    p when q ≥ 2d, q ≤ c < p and the clearing fits in the box.
    Congruence at q is allowed even though c is outside its grid. -/
theorem bam_gap_two (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dy : am_mul Q e o d y u) (hc : rc_count Q e o c)
    (dc : am_mul Q e o d c v) (bound : Box Q e o u v)
    (dd : IntrinsicSum Q d d l) (lq : Within Q e o l q)
    (hq : CountPrime Q e o q) (hp : CountPrime Q e o p)
    (qc : Within Q e o q c) (cp : Smaller Q e o c p)
    (first : BVAt Q e o q y c) (second : BVAt Q e o p y c) :
    SameRow Q c y := by
  have hv := count_mul w hd hc dc
  obtain ⟨z,vz,pz⟩ := bv_mul w hp (.inl hd) (.inl hc) (bv_equal w hp am_refl) second dy dc
  have qz : BVNull Q e o q z := by
    have vu := bv_mul w hq (.inl hd) (.inl hc) (bv_equal w hq am_refl) first dy dc
    exact bv_blank w (bv_diff w hq (bv_equal w hq am_refl) vu vz
      ((rc_add_zero w am_refl).mpr am_refl))
  obtain ⟨t,_,lc⟩ := cd_mul w (count_add w hd hd dd) hc
  have vv := ad_right w (an_group w) dd dc dc lc
  obtain ⟨a,ha,at',sign⟩ := bq_box_diff w bound (be_self w hv) (an_swap w vz) vv
  have miss : ¬ CountDvd Q e o p q := fun pq =>
    read_no_back w cp (within_trans w (divisor_within w hp.1 hq.2.1 pq) qc)
  obtain ⟨m,_,qp⟩ := cd_mul w hq.1 hp.1
  have multiple := crt_product_dvd w hq.1 hp.1 qp (bam_coprime w hp miss)
    (bam_gap w hq ha sign qz) (bam_gap w hp ha sign pz)
  obtain ⟨n,_,qn⟩ := cd_mul w hq.1 hc
  have tn := be_mono w hc lq (aq_comm w lc (cd_axis w hc)) (aq_comm w qn (cd_axis w hc))
  have ao : SameRow Q a o := by
    refine (hs_row_cases w a o).resolve_right ?_
    intro na
    have mn := within_trans w (divisor_within w (count_mul w hq.1 hp.1 qp) na multiple)
      (within_trans w at' tn)
    exact read_no_back w cp (be_order w hq.1 hq.2.1 hp.1 hc qp qn mn)
  have zo : SameRow Q z o := by
    rcases sign with za|az
    · exact am_trans za ao
    exact (rc_add_zero w ao).mp (an_swap w az)
  exact (am_cancel w nd dc dy).mpr ((rc_add_zero w zo).mp vz)

#print axioms bam_coprime
#print axioms bam_gap
#print axioms bam_gap_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
