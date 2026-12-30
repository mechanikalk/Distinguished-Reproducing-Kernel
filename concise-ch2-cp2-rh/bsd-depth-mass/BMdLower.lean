import BPyReturn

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

/-- Each original harmonic term through x fits under the term at
    tk+1 with clearing (t+1)l. Distinct indices remain distinct. -/
theorem bmd_lower (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (ts : IntrinsicSum Q t e s)
    (hl : rc_count Q e o l) (cover : BACovers Q e o i l) (sl : am_mul Q e o s l c)
    (sx : am_mul Q e o s x b) (bi : Within Q e o b i) (xi : Within Q e o x i)
    (left : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o x u)
    (right : BOScan Q e o (BNpPart Q e o (BSpRough Q e o t (BAOnes Q e)) c) o i v) :
    Within Q e o u v := by
  have hs := rc_succ ht ts
  have hc := count_mul w hs hl sl
  obtain ⟨pre,all⟩ := bmag_clears w hs sl cover xi
  have out := bsp_rough_data w (ba_ones w) ht nt
  have pos : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o →
      BSpRough Q e o t (BAOnes Q e) i y → rc_count Q e o y := by
    rintro i y _ _ (⟨_,yo⟩|⟨_,ye⟩)
    · exact rc_null yo
    exact count_move w (count_one w) (am_rev ye)
  let R := fun k n => ∃ a, am_mul Q e o t k a ∧ IntrinsicSum Q a e n
  refine bmag_pack w (R := R) (bnp_part w (ba_ones w) hl) (bnp_part w out hc)
    (fun _ _ _ _ => bnp_count w) left right ?_ ?_
  · intro k a hk nk kx read
    obtain ⟨ha,ka⟩ := bmag_ones w hl pre k a hk nk kx read
    obtain ⟨d,hd,tk⟩ := cd_mul w ht hk
    obtain ⟨n,dn⟩ := (an_group w).reversible.toProbeSum.total d e
    have hn := rc_succ hd dn
    have nn := roc_live w hd dn
    have avoid : BSpAvoid Q e o t n := by
      intro p hp pn pt
      exact bp_odd_one w hp (bhc_signed
        (cd_diff w hp.1 (count_one w) (cd_trans w pt ⟨k,hk,tk⟩) pn dn))
    obtain ⟨z,_,sk⟩ := cd_mul w hs hk
    have dk := ag_distrib w ts (aq_comm w tk (cd_axis w hk))
      (am_one_right w (cd_axis w hk)) (aq_comm w sk (cd_axis w hk))
    have nz := bds_harmonic_add w (bo_inside w) (be_pos w hk nk) dn dk
    have ni := within_trans w nz (within_trans w (be_mono w hs kx sk sx) bi)
    refine ⟨n,hn,nn,ni,⟨d,tk,dn⟩,?_⟩
    intro m nm
    obtain ⟨hm,y,ny,rule⟩ := bmag_rule w out pos hc all n m hn nn ni nm
    have ye := (ny.resolve_left (fun no => no.1 avoid)).2
    have mc := rule c (am_move w (am_one_right w (cd_axis w hc)) am_refl (am_rev ye) am_refl)
    obtain ⟨q,_,na⟩ := cd_mul w hn ha
    exact be_order w hn nn ha hm na mc (be_mono w ha nz (aq_comm w na (cd_axis w ha))
      (aq_comm w (am_compose w sk ka sl) (cd_axis w ha)))
  rintro k j a b ⟨_,tk,ea⟩ ⟨_,tj,eb⟩ ab
  exact (am_cancel w nt tk tj).mpr (rc_injective w ea eb ab)

#print axioms bmd_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
