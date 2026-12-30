import BClLate
import BClWitness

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

/-- For the original coefficients the two scales can be fixed
    before specifying how far out the common cut must lie. -/
theorem bcl_often (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) {L' : X}
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (two : IntrinsicSum Q e e p) (td : am_mul Q e o p d l)
    (dd : am_mul Q e o l l q) (dq : am_mul Q e o l q L')
    (flip : BClFlip Q e o (BUCoeff Q e o A B h) d) :
    ∃ K', rc_count Q e o K' ∧ ¬ SameRow Q K' o ∧
      BClOften Q e o (BUCoeff Q e o A B h) K' L' := by
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hl := count_mul w hp hd td
  have nl := aq_live w td np nd
  have data := (bu_reading w hA hB mask).1
  obtain ⟨s,hs,ns,scale⟩ := bmag_cover w hA hB mask nh
  obtain ⟨r,hr,four⟩ := cd_mul w hp hp
  obtain ⟨g,hg,rs⟩ := cd_mul w hr hs
  obtain ⟨k,hk,rg⟩ := cd_mul w hr hg
  have nr := aq_live w four np np
  have nk := aq_live w rg nr (aq_live w rs nr ns)
  obtain ⟨K',hK,qk⟩ := cd_mul w (count_mul w hl hl dd) hk
  refine ⟨K',hK,aq_live w qk (aq_live w dd nl nl) nk,?_⟩
  intro b hb
  obtain ⟨a,u,v,ha,na,ba,first,ku,av⟩ := bcl_witness w (bmag_size_data w data)
    (fun _ _ _ _ hit => hit.1) hs ns scale two four rs rg hb
  exact bcl_late w data (bmag_small w hA hB mask nh (bo_begin am_refl))
    hd nd flip two td dd dq hk nk qk ha na ba first ku av

/-- A fixed fraction of the unsigned total is cancelled
    arbitrarily far out on the given layer. -/
def BClFraction (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (L' : X) : Prop :=
  ∀ b, rc_count Q e o b →
    ∃ m a x c v, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o b m ∧
      BClLoss Q e o G m a x c ∧ am_mul Q e o L' c v ∧ Within Q e o a v

theorem bcl_fraction (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) {L' : X}
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (two : IntrinsicSum Q e e p) (td : am_mul Q e o p d l)
    (dd : am_mul Q e o l l q) (dq : am_mul Q e o l q L')
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (flip : BClFlip Q e o G d) : BClFraction Q e o G L' := by
  intro b hb
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have mag := bmag_size_data w data
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have hl := count_mul w (rc_succ (count_one w) two) hd td
  obtain ⟨n,add⟩ := (an_group w).reversible.toProbeSum.total b e
  have hn := rc_succ hb add
  have nn := roc_live w hb add
  obtain ⟨u,first⟩ := bo_exists w mag (rc_null am_refl) hn
  have eu := bnp_sum_hit w mag (fun _ _ _ _ hit => hit.1) hn first (count_one w)
    (am_one_live w) (be_pos w hn nn) ⟨count_one w,e,unit,.inl am_refl⟩
  have hu := (biv_seen w first (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨v,_,nu⟩ := cd_mul w hn hu
  obtain ⟨K',_,qn⟩ := cd_mul w (count_mul w hl hl dd) hn
  obtain ⟨m,a,x,c,_,_,z,hm,nm,bm,loss,_,_,lc,_,az⟩ :=
    bcl_late w data (bmag_small w hA hB mask nh path) hd nd flip two td dd dq
      hn nn qn hn nn (b := b) ⟨e,count_one w,add⟩ first nu
      (be_mono w hn eu (am_one_right w (cd_axis w hn)) nu)
  exact ⟨m,a,x,c,z,hm,nm,bm,loss,lc,az⟩

#print axioms bcl_often
#print axioms BClFraction
#print axioms bcl_fraction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
