import BYwRed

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A positive value g and an earlier negative value d obey
    z + B y = d g with B nonnegative. If y and z both stay
    above their proposed negative bounds then g fits in r + B s. -/
theorem byw_turn (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (hB : rc_count Q e o B)
    (neg : Smaller Q e o d o) (dg : am_mul Q e o d g l)
    (By : am_mul Q e o B y t) (zt : IntrinsicSum Q z t l)
    (Bs : am_mul Q e o B s u) (ru : IntrinsicSum Q r u v)
    (zr : IntrinsicSum Q z r a) (ys : IntrinsicSum Q y s b)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) : Within Q e o g v := by
  obtain ⟨h,hh,nh,dh⟩ := neg
  obtain ⟨x,_,hg'⟩ := cd_mul w hh hg
  have lx := ad_right w (an_group w) dh dg hg' am_zero_left
  obtain ⟨j,hj,Bb⟩ := cd_mul w hB hb
  obtain ⟨k,aj⟩ := (an_group w).reversible.toProbeSum.total a j
  have lv := bp_grid w zr (ag_distrib w ys By Bs Bb) aj zt ru
  have xv := az_rotate w (an_swap w lx) lv
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) v).1
  exact within_trans w (be_mono w hg (be_pos w hh nh) (am_one_right w (cd_axis w hg))
    (aq_comm w hg' (cd_axis w hg))) ⟨k,count_add w ha hj aj,xv⟩

/-- If g lies outside the larger box and g+c is nonnegative,
    it is a positive value large enough for the shift identity. -/
theorem byw_side (w : rw_marked Q e o f M D P)
    (hg : Whole Q e o g) (cl : Within Q e o c l)
    (gc : IntrinsicSum Q g c u) (hu : rc_count Q e o u)
    (big : ¬ Box Q e o g l) :
    rc_count Q e o g ∧ ¬ Within Q e o g l := by
  rcases hg with pos|⟨d,hd,dg⟩
  · exact ⟨pos,fun gl => big ⟨g,pos,gl,.inl am_refl⟩⟩
  have du := az_rotate w dg gc ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).1
  exact (big ⟨d,hd,within_trans w ⟨u,hu,du⟩ cl,.inr dg⟩).elim

/-- Increase the multiplier in the large-entry test just once to
    cover the two shifted weights. -/
theorem byw_allowance (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hB : rc_count Q e o B)
    (hb' : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (ab : IntrinsicSum Q a B t) (ct : am_mul Q e o c t u) (ue : IntrinsicSum Q u e m)
    (hv : rc_count Q e o v) (mv : am_mul Q e o m v l) (cv : am_mul Q e o c v r) :
    Within Q e o r l ∧
    ∀ i j s x y z, Within Q e o i v →
      am_mul Q e o a v j → am_mul Q e o c j s → am_mul Q e o c i x →
      am_mul Q e o B x y → IntrinsicSum Q s y z → Within Q e o z l := by
  have ht := count_add w hb' hB ab
  have et := within_trans w (be_pos w hb' na) (show Within Q e o a t from ⟨B,hB,ab⟩)
  have cm := within_trans w (be_mono w hc et (am_one_right w (cd_axis w hc)) ct)
    (show Within Q e o u m from ⟨e,count_one w,ue⟩)
  have rv := be_mono w hv cm (aq_comm w cv (cd_axis w hv)) (aq_comm w mv (cd_axis w hv))
  refine ⟨rv,?_⟩
  intro i j s x y z iv av cj ci Bx sy
  obtain ⟨k,_,Br⟩ := cd_mul w hB (count_mul w hc hv cv)
  obtain ⟨f₁,_,uv⟩ := cd_mul w (count_mul w hc ht ct) hv
  have tr := bhc_assoc w (aq_comm w ct (cd_axis w ht)) cv uv
  have ar := packet_commute w cv av cj
  have sk := ad_right w (an_group w) ab ar Br tr
  have zk := bds_harmonic_add w (bo_inside w) (be_mono w hB (be_mono w hc iv ci cv) Bx Br) sy sk
  exact within_trans w zk (be_mono w hv ⟨e,count_one w,ue⟩
    (aq_comm w uv (cd_axis w hv)) (aq_comm w mv (cd_axis w hv)))

#print axioms byw_turn
#print axioms byw_side
#print axioms byw_allowance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
