import BHwSquare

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

/-- Fading at any later layer supplies enough square endpoints to test
    for the first direction on this layer. At matching depth, bhw_high also gives
    the entire upper tail from independence. -/
theorem bhw_peaks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (jl : Within Q e o j l) (fade : BOFades Q e o (BUCoeff Q e o A B h) l) :
    (BUIndependent Q e o A B e ↔ BHwPeaks Q e o h G (BHwCut Q e o A B h d i G)) ∧
    (BHwHigh Q e o h (BHwCut Q e o A B h d i G) → BUIndependent Q e o A B e) := by
  have near := fun {c} => bhw_square (c:=c) w hA hB mask nh prime path ij jl fade
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ind k c hk hc
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨m,ke⟩ := plus k e
    obtain ⟨b,hb,gap⟩ := bhw_gap w hA hB mask nh two prime ind m (rc_succ hk ke)
    obtain ⟨t,ht,bt,ct⟩ := bzk_gather w hb hc
    obtain ⟨r,n,x,y,u,a,hr,nr,tr,rr,full,rest,unit,nn,box,au⟩ := near ht
    have bn := within_trans w bt (within_trans w tr (count_square_bound w hr rr))
    obtain ⟨v,ku,_⟩ := am_total w (cd_axis w hk) u
    obtain ⟨s,mu,_⟩ := am_total w (cd_axis w (rc_succ hk ke)) u
    obtain ⟨z,xs⟩ := plus x s
    have vz := bhw_absorb w (be_extent w au box) (ad_right w (an_group w) ke ku am_one_left mu) xs
    exact ⟨r,n,x,y,u,a,v,hr,nr,within_trans w ct tr,rr,full,rest,unit,nn,box,au,ku,
      bh_then w vz (gap i G path n x y u s z (count_mul w hr hr rr)
        (aq_live w rr nr nr) bn full rest unit mu xs)⟩
  · intro peaks
    obtain ⟨_,_,_,_,_,_,_,hr,_,_,rr,full,rest,_,_,box,au,eu,vy⟩ :=
      peaks e o (count_one w) (rc_null am_refl)
    have uv := am_congr w am_one_left eu am_refl am_refl
    exact bhw_above w hA hB mask nh two prime path (count_mul w hr hr rr) full rest box au
      (bh_then w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv⟩ vy)
  intro high
  obtain ⟨b,hb,large⟩ := high e (count_one w)
  obtain ⟨r,n,x,y,u,a,hr,nr,br,rr,full,rest,unit,_,box,au⟩ := near hb
  have hn := count_mul w hr hr rr
  exact bhw_above w hA hB mask nh two prime path hn full rest box au
    (large n y u u hn (aq_live w rr nr nr) (within_trans w br (count_square_bound w hr rr))
      rest unit am_one_left)

theorem bhw_earlier (w : rw_marked Q e o f M D P)
    (ind : BUIndependent Q e o A B k) (nk : ¬ SameRow Q k o) :
    BUIndependent Q e o A B e := by
  obtain ⟨C,chain⟩ := ind
  refine ((chain (fun i H => BUChain Q e o A B i H ∧
    (SameRow Q i o ∨ BUIndependent Q e o A B e)) ?_ ?_).2).resolve_left nk
  · exact fun _ io => ⟨bu_begin io,.inl io⟩
  rintro s t H x ⟨prior,first⟩ st pt free
  have more := bu_more prior st pt free
  refine ⟨more,.inr ?_⟩
  rcases first with so|yes
  · have te := (an_group w).single ((ag_rows w so am_refl am_refl).mp st)
      (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
    exact ⟨_,bu_index w more te⟩
  exact yes

#print axioms bhw_peaks
#print axioms bhw_earlier
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
