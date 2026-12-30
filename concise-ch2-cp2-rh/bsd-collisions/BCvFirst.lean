import BCvPrime
import BCvSpread
import BCvOften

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

/-- If both coefficients vanished then the actual mask would vanish. -/
theorem bcv_either (w : rw_marked Q e o f M D P)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    ¬ SameRow Q A o ∨ ¬ SameRow Q B o := by
  rcases hs_row_cases w A o with zero|live
  · refine .inr ?_
    intro bo
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,cube⟩,bb,jc,kb,gy,uu,ql,nr⟩ := mask
    have go := (am_zero w jc).mpr (.inr ((am_zero w cube).mpr (.inl zero)))
    have yo := (am_zero w kb).mpr (.inr ((am_zero w bb).mpr (.inl bo)))
    have uo := am_trans (am_rev ((rc_add_zero w yo).mp gy)) go
    have lo := (am_zero w uu).mpr (.inl uo)
    exact nh ((am_zero w nr).mpr (.inr ((am_zero w ql).mpr (.inr lo))))
  exact .inl live

/-- Every nonsingular equation supplies a fixed saving on every
    positive multiple of every prime off one finite support. -/
theorem bcv_saving (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) :
    ∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      BVOutside Q e o (fun p =>
        ∀ n x z l, rc_count Q e o n → ¬ SameRow Q n o → CountDvd Q e o p n →
          BUCoeff Q e o A B h n x → am_mul Q e o s x z → am_mul Q e o d n l →
          Box Q e o z l) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,two⟩ := plus e e
  obtain ⟨v,three⟩ := plus u e
  have hu := rc_succ (count_one w) two
  have hv := rc_succ hu three
  rcases bcv_either w mask nh with na|nb
  · refine bcv_spread w hA hB hh nh two hu three
      (bv_map (bv_join w (bcv_nonzero w hA na) (bv_keep hv (roc_live w hu three))) ?_)
    rintro p hp ⟨nz,good⟩ a z r l keep
    exact bcv_prime w hA hB hh hp keep nz two three good
  obtain ⟨E,BB⟩ := plus B B
  obtain ⟨t,four⟩ := plus u u
  have ne := aq_live w ((ri_double w two).mpr BB) (ri_two_live w two) nb
  have away := bcv_nonzero w (whole_add w hB hB BB) ne
  refine bcv_spread w hA hB hh nh two hv (defect_assoc w three two four)
    (bv_map (bv_join w away (bv_keep hu (ri_two_live w two))) ?_)
  rintro p hp ⟨nz,odd⟩ a z r l keep
  exact bcv_pair_bound w hA hB hh hp keep BB nz two three four odd


/-- All nonsingular equations pass the square test on the first sum,
    at every depth. -/
theorem bcv_first (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BCrSmall Q e o G := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have law := bu_law w hA hB hh
  have src := bu_data w law
  obtain ⟨d,s,hd,nd,ds,save⟩ := bcv_saving w hA hB mask nh
  exact (bcr_same w src path).mp (bcv_often w src (bsp_factor_base w law)
    (fun _ _ => bgr_initial w hA hB hh) hd nd ds save)

#print axioms bcv_either
#print axioms bcv_saving
#print axioms bcv_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
