import BCdAtPrime
import BCdAdvance
import BAFold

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

/-- An unused row contributes zero on both sides. -/
theorem bcd_unused {F : X → X → Prop}
    (no : ¬ BNpPower Q e o m ∨ ¬ BSpAvoid Q e o t m)
    (mb : BNpOnly Q e o (BSpRough Q e o t F) m b) : SameRow Q b o := by
  rcases mb with ⟨yes,⟨_,bo⟩|⟨keep,_⟩⟩|⟨_,bo⟩
  · exact bo
  · exact (no.elim (fun miss => miss yes) (fun miss => miss keep)).elim
  exact bo

/-- Every retained composite power spends at most the amount at its
    immediate predecessor. Primes need no predecessor. -/
theorem bcd_at_power (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (good : BCdGood Q e o A B h G t g)
    (hl : rc_count Q e o l) (lg : am_mul Q e o l g k)
    (hn : rc_count Q e o n)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p n →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : Within Q e o m n)
    (wt : BKAt Q e o (BAOnes Q e) n m s)
    (mb : BNpOnly Q e o (BSpRough Q e o t G) m b)
    (mc : BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)) m c)
    (unit : BPgUnit Q e o t m j) (new : BCdCredit Q e o A B G t l k m v)
    (sb : am_mul Q e o s b η) (sc : am_mul Q e o s c θ)
    (sv : am_mul Q e o s v ι) (sj : am_mul Q e o s j κ)
    (ka : am_mul Q e o k η α) (kb : am_mul Q e o k θ β)
    (ll : am_mul Q e o l κ γ) (sum : IntrinsicSum Q α γ δ)
    (more : IntrinsicSum Q δ ι z) :
    Within Q e o z β ∨ ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d n ∧
      BWsNext Q e o m d ∧ ∀ a x y r, BLAt Q e o (BAOnes Q e) (BCdCredit Q e o A B G t l k) n d a →
        am_mul Q e o e β x → am_mul Q e o e z y → IntrinsicSum Q x a r → Within Q e o y r := by
  rcases (bpg_test w ht).1 m hm nm with yes|no
  · exact .inl (bcd_at_prime w hA hB mask path ht nt hg good hl lg hn cover hm nm mn wt mb mc unit new sb sc sv sj ka kb ll sum more yes)
  have jo := (unit.resolve_left (fun h => no h.1)).2
  have go := (am_zero w ll).mpr (.inr ((am_zero w sj).mpr (.inr jo)))
  have ad := (rc_add_zero w go).mp sum
  have av := (ag_rows w (am_rev ad) am_refl am_refl).mp more
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have zero : ¬ BNpPower Q e o m ∨ ¬ BSpAvoid Q e o t m → Within Q e o z β := by
    intro off
    have vo := bcd_same w hA hB data good hm nm am_refl new (.inl ⟨off,am_refl⟩)
    have ao := (am_zero w ka).mpr (.inr ((am_zero w sb).mpr (.inr (bcd_unused off mb))))
    have bo := (am_zero w kb).mpr (.inr ((am_zero w sc).mpr (.inr (bcd_unused off mc))))
    have az := (rc_add_zero w ((am_zero w sv).mpr (.inr vo))).mp av
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (am_rev az) (am_trans ao (am_rev bo)))⟩
  rcases bnp_power_cases w hm nm with ⟨p,q,hp,pow,nq⟩|skip
  · rcases bsp_avoid_cases w ht nt hm with yes|skip
    · have ph : BNpPower Q e o m := ⟨p,q,hp,pow,nq⟩
      have old := ((mb.resolve_right (fun h => h.1 ph)).2.resolve_left (fun h => h.1 yes)).2
      have next := ((mc.resolve_right (fun h => h.1 ph)).2.resolve_left (fun h => h.1 yes)).2
      obtain ⟨j,d,prev,_,dm⟩ := (rpow_cases pow).resolve_left (fun h => nq h.1)
      have hd := bmo_count w hp.1 prev
      have nd := bmo_live w hp.2.1 prev
      have pm : CountDvd Q e o p m := ⟨d,hd,dm⟩
      have miss := yes p hp pm
      have ok := (bsp_avoid_mul w hp hd dm miss).mp yes
      have dn := within_trans w (divisor_within w hd nm ⟨p,hp.1,aq_comm w dm (cd_axis w hd)⟩) mn
      rcases rpow_cases prev with ⟨_,de⟩|⟨r,a,pa,rj,pd⟩
      · have mp := am_congr w dm (am_one_right w (cd_axis w hp.1)) am_refl de
        exact (no ⟨bpg_move w hp (am_rev mp),fun mt => miss (cd_move w mt mp am_refl)⟩).elim
      refine .inr ⟨d,hd,nd,dn,⟨p,j,hp,prev,roc_live w (rpow_count pa) rj,dm⟩,?_⟩
      rintro U x y R ⟨u,L,read,first,uL⟩ ex ey xU
      obtain ⟨N,Np,_,_⟩ := bu_count w hA hB hp
      have Nl := cover p hp (within_trans w (divisor_within w hp.1 nm pm) mn) N Np
        (((good p hp miss).2 N Np).2.1)
      have hu := (bcd_credit w hA hB data ht nt hg good hl lg).2 d u hd nd read
      have hs := bcd_spacing_count w hn hm nm wt
      obtain ⟨D',dx⟩ := (bo_repeat_data w data).1 d hd nd
      obtain ⟨I',_,pu⟩ := cd_mul w hp.1 hu
      obtain ⟨J',kx,_⟩ := am_total w (cd_axis w (count_mul w hl hg lg)) D'
      obtain ⟨T,ji⟩ := (an_group w).reversible.toProbeSum.total J' I'
      obtain ⟨vr,xy⟩ := bcd_advance w hA hB mask path ht nt hg good hl lg hp pa pd dm Np Nl
        ok yes dx old next read new pu kx ji
      obtain ⟨V,_,ps⟩ := cd_mul w hp.1 hs
      have ww := bcd_spacing w hn hd nd hp dm first wt ps
      have bx := (ag_rows w (am_congr w ex am_one_left am_refl am_refl) am_refl am_refl).mp xU
      have yz := am_congr w ey am_one_left am_refl am_refl
      exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yz⟩
        (bcd_local_higher w hs hu ww ps pu kx ji vr xy sb sc sv
          (aq_comm w uL (cd_axis w (bcd_spacing_count w hn hd nd first))) ka kb av bx)
    exact .inl (zero (.inr skip))
  exact .inl (zero (.inl skip))

#print axioms bcd_unused
#print axioms bcd_at_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
