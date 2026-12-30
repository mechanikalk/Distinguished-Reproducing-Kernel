import BYsModel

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

/-- A single cutoff works for every nonnegative scan bounded by c times
    the index, with the same bound after multiplying by the number of
    distinct prime divisors outside t. The row may depend on n. -/
theorem byt_average (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (hm : rc_count Q e o m) :
    ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∀ G : X → X → Prop,
      (∀ a y, rc_count Q e o a → ¬ SameRow Q a o → G a y → rc_count Q e o y) →
      (∀ a x y u v, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a n →
        BODiv Q e o (BPgUnit Q e o t) a x → G a y →
        am_mul Q e o x y u → am_mul Q e o c a v →
        Within Q e o y v ∧ Within Q e o u v) →
      ∀ y v q, BOScan Q e o G o n y → am_mul Q e o m y v →
        am_mul Q e o n n q → Within Q e o v q := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨r,four⟩ := plus p p
  have hr := count_add w hp hp four
  have nr := fun ro => ri_two_live w two (ro_proper w (roc_nonnegative w hp)
    (roc_nonnegative w hp) ((ag_rows w am_refl am_refl ro).mp four)).1
  obtain ⟨k,hk,rc⟩ := cd_mul w hr hc
  have nk := aq_live w rc nr nc
  obtain ⟨a,ha,km⟩ := cd_mul w hk hm
  obtain ⟨b,hb,pa⟩ := cd_mul w hp ha
  obtain ⟨l,hl,late⟩ := bpg_prefix w hb t ht nt
  refine ⟨l,hl,?_⟩
  intro n hn nn ln G pos cap y v q scan my sq
  have hy := bsz_div_scan w pos scan
  have hq := count_mul w hn hn sq
  have freq := bo_repeat_data w (bpg_unit w ht)
  obtain ⟨s,full⟩ := bo_exists w freq (rc_null am_refl) hn
  have hs := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) full
  obtain ⟨g,hg,an'⟩ := cd_mul w ha hn
  obtain ⟨u,_,bn⟩ := cd_mul w hb hn
  obtain ⟨z,ss⟩ := plus s s
  have gs := be_order w hp (ri_two_live w two) hg hs (bhc_assoc w pa an' bn)
    ((ri_double w two).mpr ss) (late n s u z hn ln full bn ss)
  obtain ⟨L,hL,nq⟩ := cd_mul w hn hq
  obtain ⟨J,_,kL⟩ := cd_mul w hk hL
  obtain ⟨f',_,sy⟩ := cd_mul w hs hy
  have fc : Within Q e o f' J := by
    obtain ⟨x,hx,cn⟩ := cd_mul w hc hn
    obtain ⟨i,hi,nx⟩ := cd_mul w hn hx
    obtain ⟨j,_,ni⟩ := cd_mul w hn hi
    have cq := packet_commute w sq cn nx
    have cl := packet_commute w nq cq ni
    refine bpf_average w hx ht (count_one w) hn pos ?_ ?_ full scan nx ni two four
      (bhc_assoc w rc cl kL) sy
    · intro i y hi ni lim iy
      obtain ⟨x,freq'⟩ := freq.1 i hi ni
      have hx := bsz_div_scan w (bpg_pos w) freq'
      obtain ⟨v,_,xy⟩ := cd_mul w hx (pos i y hi ni iy)
      obtain ⟨d,_,ci⟩ := cd_mul w hc hi
      exact within_trans w (cap i x y v d hi ni lim freq' iy xy ci).1 (be_mono w hc lim ci cn)
    intro i x y u v hi ni lim freq' iy xy ev
    obtain ⟨d,_,ci⟩ := cd_mul w hc hi
    have xv := am_congr w am_one_left ev am_refl am_refl
    exact within_trans w (cap i x y u d hi ni lim freq' iy xy ci).2
      (be_mono w hc lim ci (am_move w cn am_refl am_refl xv))
  obtain ⟨i,hi,kn⟩ := cd_mul w hk hn
  obtain ⟨x,_,gy⟩ := cd_mul w hg hy
  obtain ⟨l',_,mn⟩ := cd_mul w hm hn
  have im := am_compose w kn (aq_comm w mn (cd_axis w hn)) (bhc_assoc w km mn an')
  exact be_order w hi (aq_live w kn nk nn) (count_mul w hm hy my) hq
    (bhc_assoc w im my gy) (am_compose w kn nq kL)
    (within_trans w (be_mono w hy gs (aq_comm w gy (cd_axis w hy))
      (aq_comm w sy (cd_axis w hy))) fc)

#print axioms byt_average
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
