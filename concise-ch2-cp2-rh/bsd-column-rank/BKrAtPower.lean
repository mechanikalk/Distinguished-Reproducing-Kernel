import BKrAtPrime
import BKrAdvance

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Pay the increase at the current power using only its predecessor. -/
theorem bkr_at_power (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ij : IntrinsicSum Q i e j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (good : BKrGood Q e o h G j a s t)
    (ss : IntrinsicSum Q s s μ) (Ss : IntrinsicSum Q μ s ν) (Te : IntrinsicSum Q ν e k)
    (hl : rc_count Q e o l) (lk : am_mul Q e o l k g)
    (hn : rc_count Q e o n)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p n →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : Within Q e o m n)
    (wt : BKAt Q e o (BAOnes Q e) n m x₁)
    (mb : BNpOnly Q e o (BSpRough Q e o t G) m b)
    (mc : BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)) m c)
    (unit : BPgUnit Q e o t m k₁) (new : BKrCredit Q e o A B G r t l m v)
    (sb : am_mul Q e o x₁ b η) (sc : am_mul Q e o x₁ c θ)
    (sv : am_mul Q e o x₁ v ι) (sj : am_mul Q e o x₁ k₁ κ)
    (la : am_mul Q e o l η α) (lb : am_mul Q e o l θ β)
    (gg : am_mul Q e o g κ γ) (sum : IntrinsicSum Q α γ δ)
    (more : IntrinsicSum Q β ι z) :
    Within Q e o z δ ∨ ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d n ∧
      BWsNext Q e o m d ∧ ∀ a x y r', BLAt Q e o (BAOnes Q e) (BKrCredit Q e o A B G r t l) n d a →
        am_mul Q e o e δ x → am_mul Q e o e z y → IntrinsicSum Q x a r' → Within Q e o y r' := by
  rcases (bpg_test w ht).1 m hm nm with yes|no
  · exact .inl (bkr_at_prime w hA hB mask path hr cut ij ht nt ha as' good ss Ss Te hl lk hn cover hm nm mn wt mb mc unit new sb sc sv sj la lb gg sum more yes)
  have jo := (unit.resolve_left (fun h => no h.1)).2
  have go := (am_zero w gg).mpr (.inr ((am_zero w sj).mpr (.inr jo)))
  have ad := (rc_add_zero w go).mp sum
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have zero : ¬ BNpPower Q e o m ∨ ¬ BSpAvoid Q e o t m → Within Q e o z δ := by
    intro off
    have vo := bkr_same w hA hB data hr hm nm am_refl new (.inl ⟨off,am_refl⟩)
    have ao := (am_zero w la).mpr (.inr ((am_zero w sb).mpr (.inr (bcd_unused off mb))))
    have bo := (am_zero w lb).mpr (.inr ((am_zero w sc).mpr (.inr (bcd_unused off mc))))
    have bz := (rc_add_zero w ((am_zero w sv).mpr (.inr vo))).mp more
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (am_rev bz) (am_trans bo (am_trans (am_rev ao) ad)))⟩
  rcases bnp_power_cases w hm nm with ⟨p,q,hp,pow,nq⟩|skip
  · rcases bsp_avoid_cases w ht nt hm with yes|skip
    · have ph : BNpPower Q e o m := ⟨p,q,hp,pow,nq⟩
      have old := ((mb.resolve_right (fun h => h.1 ph)).2.resolve_left (fun h => h.1 yes)).2
      have next := ((mc.resolve_right (fun h => h.1 ph)).2.resolve_left (fun h => h.1 yes)).2
      obtain ⟨y₁,d,prev,_,dm⟩ := (rpow_cases pow).resolve_left (fun h => nq h.1)
      have hd := bmo_count w hp.1 prev
      have nd := bmo_live w hp.2.1 prev
      have pm : CountDvd Q e o p m := ⟨d,hd,dm⟩
      have miss := yes p hp pm
      have ok := (bsp_avoid_mul w hp hd dm miss).mp yes
      have dn := within_trans w (divisor_within w hd nm ⟨p,hp.1,aq_comm w dm (cd_axis w hd)⟩) mn
      rcases rpow_cases prev with ⟨_,de⟩|⟨r₁,a₁,pa,rj,pd⟩
      · have mp := am_congr w dm (am_one_right w (cd_axis w hp.1)) am_refl de
        exact (no ⟨bpg_move w hp (am_rev mp),fun mt => miss (cd_move w mt mp am_refl)⟩).elim
      refine .inr ⟨d,hd,nd,dn,⟨p,y₁,hp,prev,roc_live w (rpow_count pa) rj,dm⟩,?_⟩
      rintro U x y R ⟨u,L,read,first,uL⟩ ex ey xU
      obtain ⟨N,Np,_,_⟩ := bu_count w hA hB hp
      have Nl := cover p hp (within_trans w (divisor_within w hp.1 nm pm) mn) N Np
        (bkr_grid w Np).2
      have hu := (bkr_credit w hA hB mask path hr cut ht nt ha as' good hl).2 d u hd nd read
      have hw := bcd_spacing_count w hn hm nm wt
      obtain ⟨D',dx⟩ := (bo_repeat_data w data).1 d hd nd
      obtain ⟨I',_,pu⟩ := cd_mul w hp.1 hu
      obtain ⟨J',lx,_⟩ := am_total w (cd_axis w hl) D'
      obtain ⟨T,ji⟩ := (an_group w).reversible.toProbeSum.total v J'
      obtain ⟨vr,xy⟩ := bkr_advance w hA hB mask path hr cut ij ht nt ha as' good hl
        hp pa pd dm Np Nl ok yes dx old next read new pu lx ji
      obtain ⟨V,_,ps⟩ := cd_mul w hp.1 hw
      have ww := bcd_spacing w hn hd nd hp dm first wt ps
      have xa := am_trans (am_congr w ex am_one_left am_refl am_refl) (am_rev ad)
      have bx := (ag_rows w xa am_refl am_refl).mp xU
      have yz := am_congr w ey am_one_left am_refl am_refl
      exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yz⟩
        (bkr_local_higher w hw hu ww ps pu lx ji vr xy sb sc sv
          (aq_comm w uL (cd_axis w (bcd_spacing_count w hn hd nd first))) la lb more bx)
    exact .inl (zero (.inr skip))
  exact .inl (zero (.inl skip))

#print axioms bkr_at_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
