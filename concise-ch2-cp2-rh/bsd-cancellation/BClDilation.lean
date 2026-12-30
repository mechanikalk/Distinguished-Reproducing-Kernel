import BClDilationPower
import BClDilationScale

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

/-- Separate the entire p-power in the given input, including a
    possible zeroth power. The same cofactor remains at p² times
    the input. Its signed reading multiplies both column values. -/
theorem bcl_one (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (pp : am_mul Q e o p p d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) e G) :
    BClFlip Q e o G d := by
  intro m n x y hm nm dm mx ny
  let F := BUCoeff Q e o A B h
  let H := BODiv Q e o F
  have data := (bu_reading w hA hB mask).1
  have out := bo_repeat_data w data
  have plus := (an_group w).reversible.toProbeSum.total
  have start := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have direct : BORepeat Q e o F e H := bo_more (bo_begin am_refl) start
  have agree := (bo_layers w data data direct path am_refl).mpr
    (fun i u v hi ni => data.2.2 i i u v hi ni am_refl)
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 direct
  obtain ⟨k,a,l,pow,hl,pl,al⟩ : ∃ k a l, rpow_at Q e o p k a ∧
      rc_count Q e o l ∧ ¬ CountDvd Q e o p l ∧ am_mul Q e o a l m := by
    rcases cd_decide w hp.1 hm with hit|miss
    · obtain ⟨k,a,l,_,_,pow,hl,pl,al⟩ := bx_block_exists w hm nm hp hit
      exact ⟨k,a,l,pow,hl,pl,al⟩
    exact ⟨o,e,m,rpow_zero (cd_axis w hp.1),hm,miss,am_one_left⟩
  have nl := fun lo => pl (cd_zero w hp.1 lo)
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨b,hb,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨c,hc,pb⟩ := cd_mul w hp.1 hb
  have nb := aq_live w pa hp.2.1 na
  have hn := count_mul w (count_mul w hp.1 hp.1 pp) hm dm
  have nn := aq_live w dm (aq_live w pp hp.2.1 hp.2.1) nm
  obtain ⟨u,au⟩ := out.1 a ha na
  obtain ⟨v,bv⟩ := out.1 b hb nb
  obtain ⟨z,cz⟩ := out.1 c hc (aq_live w pb hp.2.1 nb)
  obtain ⟨nu,_,r,pu,rz⟩ := bcl_power w hA hB mask hp keep blank pp pow b c u v z pa pb au bv cz
  have sign := bcl_compare w hp (out.2.1 a u ha na au) (count_one w)
    (fun hu => be_pos w hu nu) pu rz
  obtain ⟨j,kj⟩ := plus k e
  obtain ⟨i,ji⟩ := plus j e
  have pow' := rpow_succ (rpow_succ pow kj pa) ji pb
  have cl := am_compose w (am_compose w pp pa pb) al dm
  obtain ⟨t,lt⟩ := out.1 l hl nl
  obtain ⟨x',mx'⟩ := out.1 m hm nm
  obtain ⟨y',ny'⟩ := out.1 n hn nn
  have ut := fac p k a l m u t x' hp pow hl pl al au lt mx'
  have zt := fac p i c l n z t y' hp pow' hl pl cl cz lt ny'
  exact bcl_dilate w (out.2.1 l t hl nl lt)
    (am_move w ut am_refl am_refl (agree m x' x hm nm mx' mx))
    (am_move w zt am_refl am_refl (agree n y' y hn nn ny' ny)) sign

#print axioms bcl_one
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
