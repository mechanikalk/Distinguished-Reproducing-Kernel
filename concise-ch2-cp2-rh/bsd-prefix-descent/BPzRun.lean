import BPzBound
import BPzScale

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

/-- At a fixed magnification, bound every prefix by the finite initial
    cost plus its length. In the induction the shorter prefix uses
    exactly the same common multiple. -/
theorem bpz_run (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (bound : BPzBound Q e o G) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ c, rc_count Q e o c ∧ ∀ n, rc_count Q e o n →
      ∀ l u x y t z, rc_count Q e o l → ¬ SameRow Q l o → BACovers Q e o n l →
      BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o n u →
      am_mul Q e o k u x → am_mul Q e o l c y → am_mul Q e o l n t →
      IntrinsicSum Q y t z → Within Q e o x z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,two⟩ := plus e e
  obtain ⟨v,four⟩ := plus u u
  obtain ⟨p,eight⟩ := plus v v
  obtain ⟨q,sixteen⟩ := plus p p
  have hu := rc_succ (count_one w) two
  have hv := count_add w hu hu four
  have hp := count_add w hv hv eight
  have nu := ri_two_live w two
  have nv := aq_live w ((ri_double w two).mpr four) nu nu
  have np := aq_live w ((ri_double w two).mpr eight) nu nv
  have nq := aq_live w ((ri_double w two).mpr sixteen) nu np
  obtain ⟨K₀,hK,scale⟩ := cd_mul w (count_add w hp hp sixteen) hk
  obtain ⟨b,hb,late⟩ := bound K₀ hK (aq_live w scale nq nk)
  obtain ⟨D₀,cut⟩ := plus b v
  obtain ⟨c,hc,early⟩ := bpz_early w data hk (count_add w hb hv cut)
  refine ⟨c,hc,?_⟩
  intro n hn
  refine row_count_descent w (fun i => ∀ l u x y t z, rc_count Q e o l → ¬ SameRow Q l o →
    BACovers Q e o i l →
    BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o i u →
    am_mul Q e o k u x → am_mul Q e o l c y → am_mul Q e o l i t →
    IntrinsicSum Q y t z → Within Q e o x z) ?_ hn
  intro i hi ih l U₀ x y t z hl nl cover read ku lc li yt
  obtain ⟨d,hd,id'|cutd⟩ := rc_distance w hi (count_add w hb hv cut)
  · exact within_trans w (early i l U₀ x y ⟨d,hd,id'⟩ hl read ku lc)
      ⟨t,count_mul w hl hi li,yt⟩
  have bi := within_trans w ⟨v,hv,cut⟩ ⟨d,hd,cutd⟩
  have vi := within_trans w ⟨b,hb,an_swap w cut⟩ ⟨d,hd,cutd⟩
  obtain ⟨a,B₀,Z₀,ha,hB,nB,ab,pb,iz,last⟩ := bpz_quarter w two four eight hi vi
  have ni : ¬ SameRow Q i o := fun io => nB
    (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hB)
      ((ag_rows w am_refl am_refl io).mp ab)).2
  obtain ⟨_,first⟩ := (bk_at_data w (ba_ones w) hi).1 e (count_one w) (am_one_live w)
  obtain ⟨V₀,total⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w data)) (rc_null am_refl) hi
  obtain ⟨_,lv,_⟩ := am_total w (cd_axis w hl) V₀
  obtain ⟨j,h,C₀,_,g,_,_,_,hj,ja,hh,hC,add,prior,scan,weight,hg,ic,gg,le,_⟩ :=
    bpz_mass w hi ha last (bsp_abel w data hi hl cover first total lv)
  obtain ⟨m,_,kg⟩ := cd_mul w hK hg
  obtain ⟨s,_,ti⟩ := cd_mul w (count_mul w hl hi li) hi
  obtain ⟨r,_,kc⟩ := cd_mul w hk hC
  obtain ⟨R₀,_,lb⟩ := cd_mul w hl hB
  have tail := bpz_scale w two four eight sixteen hk scale hl hi ni hB pb iz hC hg ic gg le
    kg li ti (late i l g m t s hi ni bi hl nl cover weight kg li ti) kc lb
  have ji := within_trans w ja ⟨B₀,hB,ab⟩
  obtain ⟨L₀,_,lj⟩ := cd_mul w hl hj
  obtain ⟨M₀,_,la⟩ := cd_mul w hl ha
  obtain ⟨H₀,_,kh⟩ := cd_mul w hk hh
  obtain ⟨J₀,yj⟩ := plus y L₀
  obtain ⟨A₀,ya⟩ := plus y M₀
  have prev := ih j hj (bh_then w ja ⟨B₀,hB,nB,ab⟩) l h H₀ y L₀ J₀ hl nl
    (fun r hr nr rj => cover r hr nr (within_trans w rj ji)) prior kh lc lj yj
  exact bds_harmonic_add w (within_trans w prev (bds_harmonic_add w (bo_inside w)
    (be_mono w hl ja lj la) yj ya)) tail
    (ag_distrib w add kh kc (am_move w ku am_refl (bpz_absolute w data read scan) am_refl))
    (bp_swap w (ag_distrib w ab la lb li) (an_swap w yt) (an_swap w ya))

#print axioms bpz_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
