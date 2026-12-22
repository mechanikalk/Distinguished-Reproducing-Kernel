import ParticleGradingReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Add the common increment twice and three times using the
    recovered counts. The last coefficient reads the full slope. -/
theorem particle_diagonal_steps (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (unit : SameRow Q I e) (di : IntrinsicSum Q I d J)
    (dj : IntrinsicSum Q J d N) (dn : IntrinsicSum Q N d W)
    (slope : am_mul Q e o t d a) :
    ∃ n, IntrinsicSum Q d d n ∧ IntrinsicSum Q e d J ∧
      IntrinsicSum Q e n N ∧ IntrinsicSum Q e a W := by
  obtain ⟨n,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have ed := (ag_rows w unit am_refl am_refl).mp di
  have en := az_rotate w ed dd dj
  have nd := ad_right w (an_group w) three ((ri_double w two).mpr dd) am_one_left slope
  exact ⟨n,dd,ed,en,az_rotate w en nd dn⟩

/-- The unit and quadrance moments fix the normalized diagonal
    at every point for any weights with a common increment.
    The cubic contributes the factor of three in the slope. -/
theorem particle_affine_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rd : Aligned Q e d) (unit : SameRow Q I e) (di : IntrinsicSum Q I d J)
    (dj : IntrinsicSum Q J d N) (dn : IntrinsicSum Q N d W)
    (slope : am_mul Q e o t d a)
    (op : SharedOperator Q e o K L 𝓣)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (read : hs_read Q e o true e x e o q s) :
    ∀ z, OperatorRead Q e o K 𝓣 x z ↔
      ∃ v, am_mul Q e o a q v ∧ IntrinsicSum Q e v z := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,xx,_⟩ := ap_total w x x
  obtain ⟨_,_,m,B,C,D,row⟩ := particle_row_at w kc lp two three xx
  have observed : DegreeRow Q e o K x b q s m B C D := ⟨xx,read,row.2.2⟩
  obtain ⟨_,compare⟩ := particle_operator_read w kc lp two three op weights observed
  have ct := rc_succ (rc_succ (count_one w) two) three
  have nt := roc_live w (rc_succ (count_one w) two) three
  obtain ⟨h,_,_,_,third,_⟩ := am_inverse w (am_star_axis w (rc_self w ct)) nt
  obtain ⟨p,twice⟩ := add h h
  obtain ⟨_,_,_,one,lin,_⟩ := particle_row_moments w kc lp two three third twice observed
  obtain ⟨n,dd,ed,en,ea⟩ := particle_diagonal_steps w two three unit di dj dn slope
  have ra := am_closed w slope rd
  have ah := am_compose w (aq_comm w slope rd) third (am_one_right w rd)
  have ap := particle_merge w twice ah ah dd
  have ei := (ag_rows w am_refl am_refl (am_rev unit)).mp (zero e).2
  have evaluate : ∀ v z, am_mul Q e o a q v → IntrinsicSum Q e v z →
      Blend Q e o m B C D I J N W z := by
    intro v z aq ev
    have scaled := particle_blend_scale w lin (am_zero_right w ra) ah ap (am_one_right w ra) aq
    exact particle_blend_add w one scaled ei ed en ea ev
  intro z
  constructor
  · intro hit
    obtain ⟨v,aq,_⟩ := am_total w ra q
    obtain ⟨u,ev⟩ := add e v
    have uz := particle_blend_same w (evaluate v u aq ev) ((compare z).mp hit)
    exact ⟨v,aq,(ag_rows w am_refl am_refl uz).mp ev⟩
  rintro ⟨v,aq,ev⟩
  exact (compare z).mpr (evaluate v z aq ev)

/-- The half-step graph compares the spread with half the quadrance.
    The equality is valid at every actual column, including the origin. -/
theorem particle_contrast_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rj : Aligned Q e J) (rw : Aligned Q e W)
    (half : IntrinsicSum Q J J e) (jw : IntrinsicSum Q J W o)
    (op : SharedOperator Q e o K L 𝓣)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K e J o W F' G')
    (read : hs_read Q e o true e x e o q s) :
    ∀ z, OperatorRead Q e o K 𝓣 x z ↔
      ∃ v, am_mul Q e o J q v ∧ IntrinsicSum Q z v s := by
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨b,xx,_⟩ := ap_total w x x
  obtain ⟨_,eb⟩ := group.reversible.toProbeSum.total e b
  obtain ⟨_,qs,_⟩ := (zonal_coordinate (sign:=true) w xx am_refl eb).mp read
  have ew := particle_regroup w half jw (zero J).2
  obtain ⟨a,slope,_⟩ := am_total w (an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three) W
  have test := particle_affine_diagonal w kc lp two three rw am_refl ew jw (zero W).1 slope op weights read
  obtain ⟨_,_,_,_,ea⟩ := particle_diagonal_steps w two three am_refl ew jw (zero W).1 slope
  obtain ⟨u,wq,_⟩ := am_total w rw q
  intro z
  constructor
  · intro hit
    obtain ⟨v,aq,ev⟩ := (test z).mp hit
    obtain ⟨y,jq,_⟩ := am_total w rj q
    have qv := ad_right w group ea am_one_left aq wq
    have uy := ad_right w group (an_swap w jw) wq jq am_zero_left
    have su := az_rotate w (an_swap w qs) qv ev
    exact ⟨y,jq,particle_regroup w su uy (zero s).2⟩
  rintro ⟨y,jq,zy⟩
  obtain ⟨v,aq,_⟩ := am_total w (am_closed w slope rw) q
  have qv := ad_right w group ea am_one_left aq wq
  have yu := ad_right w group jw jq wq am_zero_left
  have su := particle_regroup w zy yu (zero z).2
  exact (test z).mpr ⟨v,aq,particle_regroup w (an_swap w qs) qv su⟩

#print axioms particle_diagonal_steps
#print axioms particle_affine_diagonal
#print axioms particle_contrast_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
