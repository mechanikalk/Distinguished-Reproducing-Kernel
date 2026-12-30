import BPyWeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A reading of magnitude at least l and its opposite at the dilated
    input contribute to both sign totals. From twice the latter input
    onward, their cancellation covers m copies of l at every cut m. -/
theorem bpy_loss (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (flip : BClFlip Q e o G d)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (da : am_mul Q e o d a b) (bb : IntrinsicSum Q b b t) (bm : Within Q e o t m)
    (size : BSmSize Q e o G a x) (lx : Within Q e o l x)
    (loss : BClLoss Q e o G m y z c) (ml : am_mul Q e o m l u) :
    Within Q e o u c := by
  have grp := an_group w
  have hb := count_mul w hd ha da
  have nb := aq_live w da nd na
  have ab := divisor_within w ha nb ⟨d,hd,aq_comm w da (cd_axis w ha)⟩
  obtain ⟨s,aa⟩ := grp.reversible.toProbeSum.total a a
  have sm := within_trans w (bds_harmonic_add w ab ab aa bb) bm
  have up := bmag_part_data w data
  have neg := bnp_flip w data
  have down := bmag_part_data w neg
  obtain ⟨i,ai⟩ := up.1 a ha na
  obtain ⟨j,aj⟩ := down.1 a ha na
  obtain ⟨p,bp⟩ := up.1 b hb nb
  obtain ⟨q,bq⟩ := down.1 b hb nb
  obtain ⟨iq,jp⟩ := bcl_pair w data hd nd flip ha na da ai aj bp bq
  obtain ⟨v,left⟩ := bo_exists w (bo_sum_data w up) (rc_null am_refl) hm
  obtain ⟨r,right⟩ := bo_exists w (bo_sum_data w down) (rc_null am_refl) hm
  have both : (∃ t, IntrinsicSum Q v v t ∧ Within Q e o u t) ∧
      (∃ t, IntrinsicSum Q r r t ∧ Within Q e o u t) := by
    obtain ⟨hx,h,ah,sign⟩ := size
    obtain ⟨k,hk,lk⟩ := lx
    rcases sign with hx'|xh
    · have hi := (bmag_part w data ha na ah ai).1 (count_move w hx (am_rev hx'))
      have li : Within Q e o l i :=
        ⟨k,hk,(ag_rows w am_refl am_refl (am_trans (am_rev hx') hi)).mp lk⟩
      exact ⟨bpy_weight w up (fun _ _ _ _ => bnp_count w) hl hm ha na aa sm ai li left ml,
        bpy_weight w down (fun _ _ _ _ => bnp_count w) hl hm hb nb bb bm bq
          (within_trans w li iq) right ml⟩
    have xj := (bmag_part w neg ha na ⟨h,ah,an_swap w xh⟩ aj).1 hx
    have lj : Within Q e o l j := ⟨k,hk,(ag_rows w am_refl am_refl xj).mp lk⟩
    exact ⟨bpy_weight w up (fun _ _ _ _ => bnp_count w) hl hm hb nb bb bm bp
        (within_trans w lj jp) left ml,
      bpy_weight w down (fun _ _ _ _ => bnp_count w) hl hm ha na aa sm aj lj right ml⟩
  obtain ⟨cost,⟨_,h,read,sign⟩,_,zc⟩ := loss
  obtain ⟨vr,signed⟩ := bcl_parts w data left right cost
  have hr := signed h read
  rcases sign with hz|zh
  · obtain ⟨t,rr,k,hk,uk⟩ := both.2
    have tc := grp.cancel ((ag_rows w hz am_refl am_refl).mp (az_rotate w hr rr vr)) zc am_refl
    exact ⟨k,hk,(ag_rows w am_refl am_refl tc).mp uk⟩
  obtain ⟨t,vv,k,hk,uk⟩ := both.1
  have zv := az_rotate w zh hr (grp.reversible.toProbeSum.zero (ra_origin w) r).1
  have tc := grp.cancel (az_rotate w zv vv (an_swap w vr)) zc am_refl
  exact ⟨k,hk,(ag_rows w am_refl am_refl tc).mp uk⟩

#print axioms bpy_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
