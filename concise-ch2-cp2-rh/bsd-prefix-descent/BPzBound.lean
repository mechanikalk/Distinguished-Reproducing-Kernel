import BPzUnique
import BPzEarly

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

/-- In the signed identity the same gaps also give a definite sum
    of magnitudes, between the signed size and n times the unweighted sum. -/
theorem bpz_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (total : BOTotal Q e o (BODiv Q e o G) n v) (lv : am_mul Q e o l v z) :
    ∃ g u m, BPzWeight Q e o G n l n g ∧ rc_count Q e o g ∧ Box Q e o z g ∧
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o n u ∧
      rc_count Q e o u ∧ am_mul Q e o n u m ∧ Within Q e o g m := by
  obtain ⟨t,first⟩ := (bk_at_data w (ba_ones w) hn).1 e (count_one w) (am_one_live w)
  have mix := bsp_abel w data hn hl cover first total lv
  have last : ∀ d r x y q, rc_count Q e o d → Smaller Q e o n d → rc_count Q e o r →
      IntrinsicSum Q d d x → IntrinsicSum Q n r y → Within Q e o x y →
      IntrinsicSum Q r r q → Within Q e o n q := by
    rintro d r x y q _ ⟨a,ha,_,na⟩ hr dd nr xy rr
    obtain ⟨b,nn⟩ := (an_group w).reversible.toProbeSum.total n n
    have nd : Within Q e o n d := ⟨a,ha,na⟩
    exact within_trans w (bpg_cancel w nn nr (within_trans w
      (bds_harmonic_add w nd nd nn dd) xy)) ⟨r,hr,rr⟩
  obtain ⟨_,_,_,u,g,_,_,m,_,_,hh,hc,add,_,scan,weight,hg,_,_,_,nu,gm,box⟩ :=
    bpz_mass w hn hn last mix
  exact ⟨g,u,m,weight,hg,box,scan,count_add w hh hc add,nu,gm⟩

/-- The sum with the existing gaps, tested at the original quadratic scale. -/
def BPzBound (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o → ∃ b, rc_count Q e o b ∧
    ∀ n l g x t y, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
      BPzWeight Q e o G n l n g → am_mul Q e o k g x → am_mul Q e o l n t →
      am_mul Q e o t n y → Within Q e o x y

theorem bpz_upper (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BPzSmall Q e o G) : BPzBound Q e o G := by
  intro k hk nk
  obtain ⟨b,hb,late⟩ := small k hk nk
  refine ⟨b,hb,?_⟩
  intro n l g x t y hn nn bn hl nl cover weight kg ln tn
  obtain ⟨v,total⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w data)) (rc_null am_refl) hn
  obtain ⟨z,lv,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨h,u,m,read,_,_,scan,hu,nu,hm⟩ := bpz_read w data hn hl cover total lv
  obtain ⟨p,_,ku⟩ := cd_mul w hk hu
  obtain ⟨q,_,np⟩ := cd_mul w hn (count_mul w hk hu ku)
  have kh := am_move w kg am_refl (bpz_weight w data hn weight read) am_refl
  exact within_trans w (be_mono w hk hm kh (packet_commute w nu ku np))
    (be_mono w hn (late n l u p t hn nn bn hl nl cover scan ku ln)
      np (aq_comm w tn (cd_axis w hn)))

theorem bpz_after (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (bound : BPzBound Q e o G) : BOThin Q e o (BODiv Q e o G) := by
  intro k hk nk
  obtain ⟨b,hb,late⟩ := bound k hk nk
  refine ⟨b,hb,?_⟩
  intro n v x r hn nn bn total kv square
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hn
  obtain ⟨z,lv,_⟩ := am_total w (cd_axis w hl) v
  obtain ⟨g,_,_,weight,hg,box,_⟩ := bpz_read w data hn hl cover total lv
  obtain ⟨m,_,kg⟩ := cd_mul w hk hg
  obtain ⟨t,ht,ln⟩ := cd_mul w hl hn
  obtain ⟨y,_,tn⟩ := cd_mul w ht hn
  obtain ⟨p,kz,_⟩ := am_total w (cd_axis w hk) z
  have hv := bo_signed w (bo_sum_data w (bo_repeat_data w data)) total
  exact be_drop w hl nl (count_mul w hn hn square) (whole_mul w (.inl hk) hv kv)
    (packet_commute w kv lv kz) (bhc_assoc w ln square tn)
    (be_extent w (late n l g m t y hn nn bn hl nl cover weight kg ln tn)
      (bq_box_mul w (be_self w hk) box kz kg))

#print axioms bpz_read
#print axioms BPzBound
#print axioms bpz_upper
#print axioms bpz_after
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
