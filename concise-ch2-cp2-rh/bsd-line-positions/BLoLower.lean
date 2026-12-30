import BLoPower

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
variable {E₀ : X → Prop}


theorem blo_factor (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hx : Whole Q e o x) (nx : ¬ SameRow Q x o)
    (ax : am_mul Q e o a x y) (small : Box Q e o y t) : Within Q e o a t := by
  have lower : ∀ d k, rc_count Q e o d → ¬ SameRow Q d o →
      am_mul Q e o a d k → Box Q e o k t → Within Q e o a t :=
    fun _ _ hd nd ad bound => within_trans w (be_mono w ha (be_pos w hd nd)
      (am_one_right w (cd_axis w ha)) ad) (bk_upper w bound)
  rcases hx with hx|⟨d,hd,dx⟩
  · exact lower x y hx nx ax small
  obtain ⟨k,_,ad⟩ := cd_mul w ha hd
  have ky := ag_distrib w dx ad ax (am_zero_right w (cd_axis w ha))
  exact lower d k hd (fun do' => nx ((rc_add_zero w do').mp (an_swap w dx)))
    ad (be_neg w (an_swap w ky) small)

/-- If |8r| ≤ t with positive t, r cannot be t. The whole multiplier
    in r = gh + t is therefore nonzero, forcing 8g ≤ 9t. -/
theorem blo_lower (w : rw_marked Q e o f M D P)
    (eight : BGbEight Q e m) (hg : rc_count Q e o g)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hh : Whole Q e o h) (gh : am_mul Q e o g h l) (lt : IntrinsicSum Q l t r)
    (mr : am_mul Q e o m r s) (small : Box Q e o s t)
    (mg : am_mul Q e o m g a) (mt : am_mul Q e o m t b) (tb : IntrinsicSum Q t b c) :
    Within Q e o a c := by
  have hm := (bgb_size w eight).1
  have hb := count_mul w hm ht mt
  have nh : ¬ SameRow Q h o := by
    intro ho
    have lo := (am_zero w gh).mpr (.inr ho)
    have tr := (rc_add_zero w lo).mp (an_swap w lt)
    have bt := bk_upper w (bo_box w (am_congr w mr mt am_refl (am_rev tr)) small)
    obtain ⟨u,v,two,four,more⟩ := eight
    have hu := rc_succ (count_one w) two
    have hv := count_add w hu hu four
    have um := within_trans w (show Within Q e o u v from ⟨u,hu,four⟩) ⟨v,hv,more⟩
    obtain ⟨d,tt⟩ := (an_group w).reversible.toProbeSum.total t t
    have db := be_mono w ht um (aq_comm w ((ri_double w two).mpr tt) (cd_axis w ht))
      (aq_comm w mt (cd_axis w ht))
    exact read_no_back w ⟨t,ht,nt,tt⟩ (within_trans w db bt)
  obtain ⟨u,ml,_⟩ := am_total w (cd_axis w hm) l
  exact blo_factor w (count_mul w hm hg mg) hh nh (am_compose w mg gh ml)
    (bq_box_diff w small (be_self w hb) (ag_distrib w lt ml mt mr) tb)

#print axioms blo_factor
#print axioms blo_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
