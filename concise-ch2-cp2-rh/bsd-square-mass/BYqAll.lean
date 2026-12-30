import BYqExtend
import BYqPack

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

/-- One pair of fixed bounds for every endpoint in the tail. -/
def BYqTail (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  ∃ c, rc_count Q e o c ∧ ¬ SameRow Q c o ∧
    ∃ d k g, IntrinsicSum Q c c d ∧ rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      rc_count Q e o k ∧ ¬ SameRow Q k o ∧ rc_count Q e o g ∧ ¬ SameRow Q g o ∧
      (∀ n y, rc_count Q e o n → Within Q e o c n →
        BOScan Q e o (BSmSize Q e o G) o n y →
        ∃ z, am_mul Q e o k y z ∧ Within Q e o n z) ∧
      (∀ n y, rc_count Q e o n → Within Q e o d n →
        BOTotal Q e o (BSmSize Q e o G) n y →
        ∃ z t, am_mul Q e o n n z ∧ am_mul Q e o g y t ∧ Within Q e o z t)

/-- The square cutoff and the source spacing work simultaneously for
    the original row and after any given finite prime exclusion. -/
theorem byq_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (nh : ¬ SameRow Q h o) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BYqTail Q e o (BUCoeff Q e o A B h) ∧
    BYqTail Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) := by
  have data := bu_data w (bu_law w hA hB hh)
  obtain ⟨b,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hb := rc_succ (count_one w) two
  obtain ⟨c,hc,four⟩ := cd_mul w hb hb
  obtain ⟨q,_,hq,_,keep,qt,bq⟩ := bv_witness w
    (bv_join w (bv_keep hh nh) (bv_join w (bv_keep ht nt) (bce_after w hb)))
  obtain ⟨l,hl,nl,blocks⟩ := byq_blocks w hA hB hh hq keep two bq
  obtain ⟨d,hd,cl⟩ := cd_mul w hc hl
  have nb := ri_two_live w two
  have nd := aq_live w cl (aq_live w four nb nb) nl
  obtain ⟨a,ha,hq'⟩ := cd_mul w hh hq.1
  obtain ⟨j,hj,at'⟩ := cd_mul w ha ht
  obtain ⟨s,hs,jd⟩ := cd_mul w hj hd
  have ns := aq_live w jd (aq_live w at' (aq_live w hq' nh hq.2.1) nt) nd
  obtain ⟨g,hg,ss⟩ := cd_mul w hs hs
  have ng := aq_live w ss ns ns
  have js : CountDvd Q e o j s := ⟨d,hd,jd⟩
  have as' := cd_trans w (show CountDvd Q e o a j from ⟨t,ht,at'⟩) js
  have ts := cd_trans w (show CountDvd Q e o t j from ⟨a,ha,aq_comm w at' (cd_axis w ht)⟩) js
  have hs' := cd_trans w (show CountDvd Q e o h a from ⟨q,hq.1,hq'⟩) as'
  have qs := cd_trans w (show CountDvd Q e o q a from ⟨h,hh,aq_comm w hq' (cd_axis w hq.1)⟩) as'
  have dg := divisor_within w hd ng
    (cd_trans w (show CountDvd Q e o d s from ⟨j,hj,aq_comm w jd (cd_axis w hd)⟩) ⟨s,hs,ss⟩)
  have both : ∀ r u v n, rc_count Q e o r → ¬ SameRow Q r o →
      am_mul Q e o s r u → am_mul Q e o r r v → am_mul Q e o u u n →
      (∀ y, BOScan Q e o (BSmSize Q e o (BUCoeff Q e o A B h)) o n y → Within Q e o v y) ∧
      (∀ y, BOScan Q e o (BSmSize Q e o (BSpRough Q e o t (BUCoeff Q e o A B h))) o n y →
        Within Q e o v y) := by
    intro r u v n hr nr sr rr uu
    have hu := count_mul w hs hr sr
    refine byq_pack w data hq ht nt qt hs ns ts hr nr sr rr (count_mul w hu hu uu) ?_
    intro m hm nm mu ok
    exact byq_extend w two four hl nl cl hs ss dg hr sr rr uu hm nm mu
      (blocks m hm nm (fun _ hp div ph => ok _ hp div (cd_trans w ph hs'))
        (fun _ hp div pq => ok _ hp div (cd_trans w pq qs)))
  exact ⟨⟨g,hg,ng,byq_tail w data hs ns ss
    (fun _ _ _ _ y hr nr sr rr uu => (both _ _ _ _ hr nr sr rr uu).1 y)⟩,
    ⟨g,hg,ng,byq_tail w (bsp_rough_data w data ht nt) hs ns ss
      (fun _ _ _ _ y hr nr sr rr uu => (both _ _ _ _ hr nr sr rr uu).2 y)⟩⟩

#print axioms BYqTail
#print axioms byq_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
