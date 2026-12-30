import BYaPeriod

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

/-- For either zero coefficient a single residue test suffices.
    The moduli three and four come from the existing grid counts. -/
theorem bya_axes (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (axis : SameRow Q A o ∨ SameRow Q B o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ u z j k, IntrinsicSum Q e e u ∧ rc_count Q e o z ∧ ¬ SameRow Q z o ∧
      BSpAvoid Q e o t z ∧ BSpAvoid Q e o h z ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p z →
        ∀ y, BUCoeff Q e o A B h p y → SameRow Q y o) ∧
      BOScan Q e o (BSpRough Q e o z (BAOnes Q e)) o z j ∧
      am_mul Q e o u j k ∧ Within Q e o k z := by
  obtain ⟨hh,⟨u,two,hu,uh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have data := (bu_reading w hA hB mask).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,three⟩ := plus u e
  have hv := count_prime_three w two three
  obtain ⟨b,hb,ht'⟩ := cd_mul w hh ht
  obtain ⟨s,hs,vb⟩ := cd_mul w hv.1 hb
  have ns := aq_live w vb hv.2.1 (aq_live w ht' nh nt)
  have bs : CountDvd Q e o b s := ⟨v,hv.1,aq_comm w vb (cd_axis w hb)⟩
  have hs' := cd_trans w (show CountDvd Q e o h b from ⟨t,ht,ht'⟩) bs
  have ts := cd_trans w (show CountDvd Q e o t b from ⟨h,hh,aq_comm w ht' (cd_axis w ht)⟩) bs
  obtain ⟨q,hq,qs,_,qo⟩ : ∃ q, CountPrime Q e o q ∧ ¬ CountDvd Q e o q s ∧
      ¬ CountDvd Q e o q h ∧ BUCoeff Q e o A B h q o :=
    axis.elim (fun az => bcl_axis w hA hB mask nh az hs ns)
      (fun bz => bcl_blank w hA hB mask nh bz hs ns)
  obtain ⟨d,hd,nd,ud,blank⟩ : ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Smaller Q e o u d ∧
      ∀ p a, CountPrime Q e o p → ¬ CountDvd Q e o p s →
        rc_count Q e o a → IntrinsicSum Q a e p → ¬ CountDvd Q e o d a →
        ∀ y, BUCoeff Q e o A B h p y → SameRow Q y o := by
    rcases axis with az|bz
    · refine ⟨v,hv.1,hv.2.1,⟨e,count_one w,am_one_live w,three⟩,?_⟩
      intro p a hp ps _ ap va y py'
      exact bcl_axis_trace w hA hB hh two three hp
        (fun pv => ps (cd_trans w pv ⟨b,hb,vb⟩)) ap va az (fun ph => ps (cd_trans w ph hs')) py'
    obtain ⟨d,four⟩ := plus v e
    refine ⟨d,rc_succ hv.1 four,roc_live w hv.1 four,
      ⟨u,hu.1,hu.2.1,az_rotate w three two four⟩,?_⟩
    intro p a hp ps ha ap da y py'
    have ph : ¬ CountDvd Q e o p h := fun ph => ps (cd_trans w ph hs')
    refine bcl_zero w hA hB hh bz hp ph ?_ two three four py'
    intro root
    rcases (count_prime_root_iff w hp two three four).mp root with pu|pe
    · exact ph (cd_move w uh (am_rev pu) am_refl)
    exact da (residue_gap_dvd w (rc_succ hv.1 four) ha (an_swap w ap) (residue_symm pe))
  obtain ⟨z,j,k,hz,nz,clean,zeros,period,uj,kz⟩ :=
    bya_period w data hs ns hd nd two ud blank hq qs qo
  exact ⟨u,z,j,k,two,hz,nz,fun p hp pz pt => clean p hp pz (cd_trans w pt ts),
    fun p hp pz ph => clean p hp pz (cd_trans w ph hs'),zeros,period,uj,kz⟩

/-- The prime squares in the original row pay half a unit after
    every finite exclusion, without a bound on the signed sums. -/
theorem bya_hit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (axis : SameRow Q A o ∨ SameRow Q B o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (two : IntrinsicSum Q e e p) :
    BWsHit Q e o (BSpRough Q e o t (BUCoeff Q e o A B h)) p := by
  obtain ⟨u,z,j,k,ee,hz,nz,clean,keep,zeros,period,uj,kz⟩ := bya_axes w hA hB mask nh axis ht nt
  exact bxy_zero w hA hB mask ht nt hz nz clean keep zeros period two
    (am_move w uj ((an_group w).single ee two) am_refl am_refl) kz

#print axioms bya_axes
#print axioms bya_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
