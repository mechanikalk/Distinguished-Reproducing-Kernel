import BPyReturn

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

/-- Look through the original prefix for a negative entry. If every
    entry is a count, both sums agree with their magnitude scans. -/
theorem bmd_extract_cut (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (loss : BClLoss Q e o F m a x c) (nc : ¬ SameRow Q c o) :
    ∃ i y, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Within Q e o i m ∧
      F i y ∧ Smaller Q e o y o := by
  let up := fun n => ∀ i y, rc_count Q e o i → ¬ SameRow Q i o →
    Within Q e o i n → F i y → rc_count Q e o y
  let down := fun n => ∃ i y, rc_count Q e o i ∧ ¬ SameRow Q i o ∧ Within Q e o i n ∧
    F i y ∧ Smaller Q e o y o
  have search : up m ∨ down m := by
    refine rc_induct hm (fun n => up n ∨ down n) ?_ ?_
    · intro n no
      refine .inl ?_
      rintro i y hi ni ⟨b,hb,ib⟩ _
      exact (ni (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hb)
        ((ag_rows w am_refl am_refl no).mp ib)).1).elim
    intro n j hn prev nj
    rcases prev with all|⟨i,y,hi,ni,bound,iy,neg⟩
    · have hj := rc_succ hn nj
      have live := roc_live w hn nj
      obtain ⟨z,jz⟩ := data.1 j hj live
      have ho : rc_count Q e o o := rc_null am_refl
      rcases bsp_compare w ho (data.2.1 j z hj live jz) with ⟨u,hu,ou⟩|neg
      · refine .inl ?_
        intro i y hi ni bound iy
        rcases hs_row_cases w i j with eq|ne
        · exact count_move w (count_add w ho hu ou)
            (data.2.2 j i z y hj live (am_rev eq) jz iy)
        exact all i y hi ni (bqh_back w nj bound ne) iy
      exact .inr ⟨j,z,hj,live,bo_inside w,jz,neg⟩
    exact .inr ⟨i,y,hi,ni,within_trans w bound ⟨e,count_one w,nj⟩,iy,neg⟩
  refine search.resolve_left ?_
  intro all
  obtain ⟨cost,mag,_,xc⟩ := loss
  obtain ⟨_,s,read,_⟩ := id mag
  have size := bmag_size_data w data
  have sa : SameRow Q s a := by
    refine bo_prefix w am_refl ?_ read cost am_refl
    intro i j u v _ _ bound ij iu jv
    refine bo_prefix w am_refl ?_ iu jv ij
    intro d r y z hd nd di dr dy rz
    exact size.2.2 d r y z hd nd dr
      ⟨all d y hd nd (within_trans w di bound) dy,y,dy,.inl am_refl⟩ rz
  have ha := (biv_seen w cost (fun _ _ _ _ _ scan =>
    (biv_seen w scan (fun _ _ _ _ _ hit => hit.1)).1)).1
  have xa := (bmag_size_data w (bo_sum_data w (bo_sum_data w data))).2.2 m m x a hm nm
    am_refl mag ⟨ha,s,read,.inl sa⟩
  exact nc ((an_group w).cancel xc ((rc_add_zero w am_refl).mpr xa) am_refl)

/-- The negative prime power lies within the very cut witnessing loss.
    Its exponent is positive and its prime avoids the given support. -/
theorem bmd_extract_bound (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (loss : BClLoss Q e o (BSpRough Q e o t G) m a x c) (nc : ¬ SameRow Q c o) :
    ∃ p k d y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ rpow_at Q e o p k d ∧
      ¬ SameRow Q k o ∧ Within Q e o d m ∧ G d y ∧ Smaller Q e o y o := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have unit := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨n,z,hn,nn,bound,nz,neg⟩ := bmd_extract_cut w (bsp_rough_data w data ht nt)
    hm nm loss nc
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨avoid,read⟩ := nz.resolve_left (fun bad => read_no_back w neg
    ⟨z,rc_null bad.2,(zero z).1⟩)
  obtain ⟨p,k,d,b,y,block,dy,ny⟩ := bnp_power_pick w data unit fac hn nn read neg
  obtain ⟨hd,_,_,_,_,pd,_⟩ := bx_block_info w block
  obtain ⟨hp,nk,pow,hb,_,db⟩ := block
  have dn : CountDvd Q e o d n := ⟨b,hb,db⟩
  exact ⟨p,k,d,y,hp,avoid p hp (cd_trans w pd dn),pow,nk,
    within_trans w (divisor_within w hd nn dn) bound,dy,ny⟩

#print axioms bmd_extract_cut
#print axioms bmd_extract_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
