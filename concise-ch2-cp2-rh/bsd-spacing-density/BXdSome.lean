import BXdReverse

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

/-- Three is the first nontrivial dense period. The prime is already
    omitted from the original row for every one of the cubics. -/
theorem bxd_three (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e a)
    (three : IntrinsicSum Q a e t) :
    BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t a ∧ BXdDense Q e o t a := by
  have hp := count_prime_three w two three
  have he := count_one w
  have ne := am_one_live w
  have unit := bo_initial w (cd_zero w he am_refl)
    (bsp_rough_one w he ne (show BAOnes Q e e e from am_refl))
  obtain ⟨v,seen⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hp.1 hp.2.1)
    (rc_null am_refl) hp.1
  have miss : ¬ CountDvd Q e o t e := bsp_avoid_unit w t t hp (cd_self w hp.1)
  have ae := (bop_density w hp he ne (am_one_right w (cd_axis w hp.1)) unit seen).2 miss a three
  have va := am_congr w ae (am_one_right w (cd_axis w (rc_succ he two))) am_refl am_refl
  exact ⟨ba_fold_move w seen va,e,a,he,three,two,bo_inside w⟩

/-- In the converse test the unit period is disallowed. The successful
    period must already have been reached at the given endpoint. -/
theorem bxd_some (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (all : BXdAll Q e o F) : BXdSome Q e o F := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus a e
  have hp := count_prime_three w two three
  obtain ⟨base,dense⟩ := bxd_three w two three
  have ha := rc_succ (count_one w) two
  obtain ⟨j,hj,tk⟩ := cd_mul w hp.1 hk
  obtain ⟨x,_,aj⟩ := cd_mul w ha hj
  obtain ⟨b,hb,tail⟩ := all j hj (aq_live w tk hp.2.1 nk)
  obtain ⟨c,bt⟩ := plus b t
  refine ⟨c,count_add w hb hp.1 bt,?_⟩
  intro n hn nn cn
  have out := bds_data w (bsp_rough_data w (ba_ones w) hp.1 hp.2.1) data
  obtain ⟨v,hit⟩ := (bo_sum_data w (bo_sum_data w out)).1 n hn nn
  have hv := bo_signed w (bo_sum_data w out) hit
  have bound := tail n t a x v hn nn (within_trans w ⟨t,hp.1,bt⟩ cn) hp.1 hp.2.1 base aj hit
  exact ⟨t,a,v,hp.1,hp.2.1,hp.2.2.1,within_trans w ⟨b,hb,an_swap w bt⟩ cn,base,dense,hit,
    be_reduce w hp.1 hp.2.1 hk (count_one w) hn hv tk (am_one_right w (cd_axis w hp.1))
      (be_shrink w ha (ri_two_live w two) hj hp.1 hn hv aj bound)⟩

#print axioms bxd_three
#print axioms bxd_some
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
