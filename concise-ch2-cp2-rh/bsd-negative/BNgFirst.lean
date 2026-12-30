import BMvReturn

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

/-- A negative coefficient contains a negative prime power. On that
    same retained prime descend to a positive value whose successor
    is nonpositive, allowing a zero at the crossing. -/
theorem bng_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (nx : BUCoeff Q e o A B h n x) (negative : Smaller Q e o x o) :
    ∃ p j d r u v b, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
      rpow_at Q e o p j d ∧ am_mul Q e o p d r ∧
      BUCoeff Q e o A B h d u ∧ BUCoeff Q e o A B h r v ∧
      rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o b ∧ IntrinsicSum Q v b o := by
  have read := bu_reading w hA hB mask
  have data := read.1
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have fac := bsp_factor_base w (bu_law w hA hB ((bu_mask w hA hB).2 h mask).1)
  obtain ⟨p,k,m,_,y,block,my,neg⟩ := bnp_power_pick w data unit fac hn nn nx negative
  have hp := block.1
  obtain ⟨_,_,_,_,_,pm,_⟩ := bx_block_info w block
  have keep : ¬ CountDvd Q e o p h := by
    intro hit
    have yo := (read.2.1 p hp).2 hit m y pm my
    exact read_no_back w neg ⟨y,rc_null yo,((an_group w).reversible.toProbeSum.zero (ra_origin w) y).1⟩
  obtain ⟨z,hz,_,yz⟩ := neg
  refine ⟨p,?_⟩
  refine rpow_induct block.2.2.1 (fun _ r => ∀ v b,
    BUCoeff Q e o A B h r v → rc_count Q e o b → IntrinsicSum Q v b o →
    ∃ j d r u v b, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
      rpow_at Q e o p j d ∧ am_mul Q e o p d r ∧
      BUCoeff Q e o A B h d u ∧ BUCoeff Q e o A B h r v ∧
      rc_count Q e o u ∧ ¬ SameRow Q u o ∧ rc_count Q e o b ∧ IntrinsicSum Q v b o)
    ?_ ?_ y z my hz yz
  · intro _ r _ re v b rv hb vb
    have ev := data.2.2 e r e v (count_one w) (am_one_live w) (am_rev re) unit rv
    exact (am_one_live w (ro_proper w (roc_nonnegative w (count_one w)) (roc_nonnegative w hb)
      ((ag_rows w ev am_refl am_refl).mpr vb)).1).elim
  intro j _ d r pow ih _ pd v b rv hb vb
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  obtain ⟨u,du⟩ := data.1 d hd nd
  rcases data.2.1 d u hd nd du with hu|⟨c,hc,cu⟩
  · rcases hs_row_cases w u o with uo|nu
    · exact ih u o du (rc_null am_refl) ((rc_add_zero w am_refl).mpr uo)
    exact ⟨j,d,r,u,v,b,hp,keep,pow,pd,du,rv,hu,nu,hb,vb⟩
  exact ih u c du hc (an_swap w cu)

#print axioms bng_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
