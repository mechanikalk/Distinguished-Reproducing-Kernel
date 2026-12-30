import BZkReturn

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

/-- An extra hit is a prime dividing t. At that step the running count
    is bounded by the prime itself. Every intervening step retains it. -/
theorem bhw_block_cap (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BPgBlock Q e o h t) d n x) : Within Q e o x t := by
  have same : ∀ a b, SameRow Q a b → Within Q e o a b :=
    fun _ _ ab => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ab⟩
  refine (scan (fun a u => Within Q e o u a ∧ Within Q e o u t) ?_ ?_).2
  · intro a u ao uo
    exact ⟨same u a (am_trans uo (am_rev ao)),t,ht,(ag_rows w uo am_refl am_refl).mpr
      (((an_group w).reversible.toProbeSum.zero (ra_origin w) t).1)⟩
  rintro a b u v _ ⟨ua,ut⟩ ab step
  have stay : SameRow Q u v → Within Q e o v b ∧ Within Q e o v t := by
    intro uv
    have vu := same v u (am_rev uv)
    exact ⟨within_trans w vu (within_trans w ua ⟨e,count_one w,ab⟩),within_trans w vu ut⟩
  rcases step with ⟨_,j,hit,uj⟩|⟨_,uv⟩
  · rcases hit with ⟨no,⟨yes,je⟩|⟨_,jo⟩⟩|⟨_,jo⟩
    · have bt : CountDvd Q e o b t :=
        (cd_decide w yes.1.1 ht).resolve_right (fun miss => no ⟨yes.1,miss⟩)
      have vb := bds_harmonic_add w ua (same j e je) uj ab
      exact ⟨vb,within_trans w vb (divisor_within w yes.1.1 nt bt)⟩
    · exact stay ((rc_add_zero w jo).mp uj)
    exact stay ((rc_add_zero w jo).mp uj)
  exact stay uv

/-- The removed primes contribute at most t copies of the endpoint
    square after the divisor pass and both ordinary scans. -/
theorem bhw_block_total (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n)
    (sum : BOTotal Q e o (BODiv Q e o (BPgBlock Q e o h t)) n y)
    (nn : am_mul Q e o n n q) (tq : am_mul Q e o t q v) : Within Q e o y v := by
  have data := bo_repeat_data w (bpg_block w hh ht)
  have pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BODiv Q e o (BPgBlock Q e o h t) i a → rc_count Q e o a :=
    fun _ _ _ _ => bsz_div_scan w (bpg_block_pos w)
  obtain ⟨a,_,na⟩ := cd_mul w hn ht
  obtain ⟨x,first⟩ := bo_exists w data (rc_null am_refl) hn
  have start := ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1
  obtain ⟨z,hz,oz,_,za⟩ := bcn_range w data (rc_null am_refl) hn start
    (bo_start am_refl am_refl) first (rc_null am_refl) ht (am_zero_right w (cd_axis w hn)) na
    (fun i b hi ni _ _ scan => ⟨⟨b,pos i b hi ni scan,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩,bhw_block_cap w ht nt scan⟩)
  have zx := (rc_add_zero w am_refl).mp (an_swap w oz)
  obtain ⟨k,hk,zk⟩ := za
  have xa : Within Q e o x a := ⟨k,hk,(ag_rows w zx am_refl am_refl).mp zk⟩
  obtain ⟨u,_,nx⟩ := cd_mul w hn (count_move w hz zx)
  have av := aq_comm w (am_compose w (aq_comm w na (cd_axis w ht)) nn tq) (cd_axis w hn)
  exact within_trans w (bcl_ceiling w data pos hn first sum nx) (be_mono w hn xa nx av)

/-- A fixed enlargement of the exclusion eventually retains at least
    half of the prime multiplicity total at every endpoint. -/
theorem bhw_unit (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (div : CountDvd Q e o h t) :
    ∃ b, rc_count Q e o b ∧ ∀ n x y z, rc_count Q e o n → Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o h)) n x →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n y →
      IntrinsicSum Q y y z → Within Q e o x z := by
  obtain ⟨b,hb,late⟩ := bpg_growth w ht nt ht
  refine ⟨b,hb,?_⟩
  intro n x y z hn bn first last yy
  have small := bpg_unit w ht
  have extra := bpg_block w hh ht
  have full := bpg_unit w hh
  obtain ⟨c,block⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w extra)) (rc_null am_refl) hn
  have yc := bpg_total_add w (bo_repeat_data w small) (bo_repeat_data w extra)
    (bo_repeat_data w full) (bpg_div_add w small extra full (bpg_split w hh ht div))
    n y c x hn last block first
  obtain ⟨q,hq,nn⟩ := cd_mul w hn hn
  obtain ⟨v,_,tq⟩ := cd_mul w ht hq
  have cy := within_trans w (bhw_block_total w hh ht nt hn block nn tq) (late n y q v hn bn last nn tq)
  exact bds_harmonic_add w (bo_inside w) cy yc yy

#print axioms bhw_block_cap
#print axioms bhw_block_total
#print axioms bhw_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
