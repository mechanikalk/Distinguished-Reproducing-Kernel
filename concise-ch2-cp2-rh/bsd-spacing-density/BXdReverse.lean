import BXdStart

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

/-- Once a global radius is known, each application uses a new cutoff
    for the signed difference. The successful periods need not agree at
    adjacent endpoints, or even at two different magnifications. -/
theorem bxd_reverse (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (some : BXdSome Q e o F) : BOThin Q e o (BODiv Q e o F) := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := plus e e
  obtain ⟨b,four⟩ := plus a a
  obtain ⟨p,be⟩ := plus b e
  obtain ⟨j,pe⟩ := plus p e
  have ha := rc_succ (count_one w) two
  have hb := count_add w ha ha four
  have hj := rc_succ (rc_succ hb be) pe
  have nj := roc_live w (rc_succ hb be) pe
  refine (be_after w).mpr ?_
  intro m hm nm
  obtain ⟨k,hk,jm⟩ := cd_mul w hj hm
  have nk := aq_live w jm nj nm
  obtain ⟨d,q,g,s,hd,bd,qg,gs,start⟩ := bxd_start w data hk nk some two four
  have finish : ∀ q g s, IntrinsicSum Q b d q → IntrinsicSum Q q e g →
      IntrinsicSum Q g e s → BEAfter Q e o (BODiv Q e o F) k s →
      BEAfter Q e o (BODiv Q e o F) k j := by
    refine rc_induct hd (fun d => ∀ q g s, IntrinsicSum Q b d q → IntrinsicSum Q q e g →
      IntrinsicSum Q g e s → BEAfter Q e o (BODiv Q e o F) k s →
      BEAfter Q e o (BODiv Q e o F) k j) ?_ ?_
    · rintro d blank q g s bd qg gs ⟨c,hc,tail⟩
      have bq := (rc_add_zero w blank).mp bd
      have pg := (an_group w).single ((ag_rows w bq am_refl am_refl).mp be) qg
      have js := (an_group w).single ((ag_rows w pg am_refl am_refl).mp pe) gs
      exact ⟨c,hc,fun n u hn nn cn orig => be_more w hn
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev js)⟩ (tail n u hn nn cn orig)⟩
    intro d D' hd ih de g s r bg gs sr old
    obtain ⟨q,bd⟩ := plus b d
    have qg := (rc_add_step w de bd).mp bg
    obtain ⟨i,re⟩ := plus r e
    obtain ⟨J,qq⟩ := plus q q
    have hq := count_add w hb hd bd
    have hr := rc_succ (rc_succ (rc_succ hq qg) gs) sr
    have room := bxd_space w two four ⟨d,hd,bd⟩ qg gs sr re qq
    obtain ⟨c,hc,delta⟩ := bxd_late w data hk hr old
    obtain ⟨l,hl,pick⟩ := some k hk nk
    obtain ⟨z,cl⟩ := plus c l
    refine ih q g s bd qg gs ⟨z,count_add w hc hl cl,?_⟩
    intro n u hn nn zn orig
    refine bxd_step w data hk hn hq qg gs sr re qq room orig
      (pick n hn nn (within_trans w ⟨c,hc,an_swap w cl⟩ zn)) ?_
    intro t m x L v z ht nt base mk hL ratio hit sub
    exact delta n t m x L u v z hn nn (within_trans w ⟨l,hl,cl⟩ zn)
      ht nt base mk hL ratio orig hit sub
  obtain ⟨c,hc,tail⟩ := finish q g s bd qg gs start
  refine ⟨c,hc,?_⟩
  intro n u hn nn cn orig
  exact be_reduce w hj nj hm (count_one w) hn
    (bo_signed w (bo_sum_data w (bo_repeat_data w data)) orig)
    jm (am_one_right w (cd_axis w hj)) (tail n u hn nn cn orig)

#print axioms bxd_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
