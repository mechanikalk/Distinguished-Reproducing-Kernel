import BYvSeek
import BYvCross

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

/-- For each fixed k and magnification m the same cutoff works for
    every interval with 2 H_N < k (H_N - H_c). The gap, both signs
    and the final crossing use a single reading of the interval. -/
theorem byv_span (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) (thin : BOThin Q e o (BODiv Q e o G))
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ c N l F u h t r s, rc_count Q e o c → Within Q e o b c →
      Within Q e o c N → rc_count Q e o N → ¬ SameRow Q N o →
      rc_count Q e o l → ¬ SameRow Q l o → BCnCovers Q e o N l →
      BOData Q e o F →
      (∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i N →
        F i y → rc_count Q e o y ∧ am_mul Q e o i y l) →
      BOScan Q e o F o c u → BOScan Q e o F o N h →
      IntrinsicSum Q u t h → am_mul Q e o k t r → IntrinsicSum Q h h s → Smaller Q e o s r →
      ∃ n v x z, rc_count Q e o n ∧ Smaller Q e o c n ∧ Within Q e o n N ∧
        BOTotal Q e o G n v ∧ am_mul Q e o m v x ∧ am_mul Q e o n n z ∧ Box Q e o x z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨q,four⟩ := plus p p
  obtain ⟨a,six⟩ := plus q p
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  have ha := count_add w hq hp six
  have na := (ro_rise w (roc_nonnegative w hq)
    ⟨roc_nonnegative w hp,ri_two_live w two⟩ six).2
  obtain ⟨d,hd,am⟩ := cd_mul w ha hm
  obtain ⟨g,hg,kd⟩ := cd_mul w hk hd
  have fade : BOFades Q e o G e :=
    ⟨_,bo_more (bo_begin am_refl) (grp.reversible.toProbeSum.zero (ra_origin w) e).1,thin⟩
  have all := biv_earlier w data (count_one w) (am_one_live w) fade
  obtain ⟨a₁,ha₁,area⟩ := bhs_area w data all hg (aq_live w kd nk (aq_live w am na nm))
  obtain ⟨d₁,hd₁,step⟩ := small m hm nm
  obtain ⟨b,hb,both⟩ := bb_middle_after w ha₁ hd₁
  refine ⟨b,hb,?_⟩
  intro c N l F u h t r s hc bc cN hN nN hl nl cover rows rule old scan ut kt hh gap
  obtain ⟨ac,dc,_⟩ := both c bc
  have hv := (biv_seen w scan (fun i y hi ni lim iy => (rule i y hi ni lim iy).1)).1
  obtain ⟨v,mass⟩ := bcn_mass_read w data hN cover
  have bounds := area N l h l h
  have seek : ∀ j, SameRow Q m j ∨ IntrinsicSum Q m j o → BYvAbove Q e o G j c N := by
    intro j sign
    refine byv_seek w data hm sign hc cN hN nN two four six hk am kd hl nl hv rows rule
      old scan ut kt hh gap mass ?_
    intro y ly
    exact bounds y hN (within_trans w ac cN) ⟨hl,nl,hv,F,rows,rule,scan⟩
      (rpow_one w (cd_axis w hl)) (rpow_one w (cd_axis w hv)) ly
  obtain ⟨j,mj⟩ := grp.reversible.onto m o
  refine byv_cross w data hm mj ?_ (seek m (.inl am_refl)) (seek j (.inr mj))
  rintro i B U Z hi ni ⟨d',hd',_,cd⟩
  exact step i B U Z hi ni (within_trans w dc ⟨d',hd',cd⟩)

#print axioms byv_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
