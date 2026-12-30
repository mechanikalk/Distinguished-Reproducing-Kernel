import BMagUnique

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

/-- A nonzero signed multiple of d has magnitude at least d. -/
theorem bmag_lower (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hd : rc_count Q e o d) (my : F m y) (ny : ¬ SameRow Q y o)
    (ev : BPEven Q e o d y) (hit : BSmSize Q e o F m a) : Within Q e o d a := by
  obtain ⟨ha,x,mx,sign⟩ := hit
  have yx := data.2.2 m m y x hm nm am_refl my mx
  have na : ¬ SameRow Q a o := by
    intro ao
    rcases sign with eq|neg
    · exact ny (am_trans yx (am_trans eq ao))
    exact ny (am_trans yx ((rc_add_zero w ao).mp (an_swap w neg)))
  obtain ⟨u,hu,du⟩ := ev
  have dx : BPEven Q e o d x := ⟨u,hu,am_move w du am_refl am_refl yx⟩
  have da : BPEven Q e o d a := by
    rcases sign with eq|neg
    · exact ⟨u,hu,am_move w du am_refl am_refl (am_trans yx eq)⟩
    exact bp_even_neg w dx (an_swap w neg)
  obtain ⟨v,hv,dv⟩ := da
  rcases hv with pos|⟨z,hz,zv⟩
  · exact divisor_within w hd na ⟨v,pos,dv⟩
  obtain ⟨i,hi,dz⟩ := cd_mul w hd hz
  have ia := ag_distrib w zv dz dv (am_zero_right w (cd_axis w hd))
  exact (na (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w ha) ia).2).elim

/-- At every prime outside a fixed finite support a nonblank first
    entry is indivisible by its prime. The support includes the mask. -/
theorem bmag_primes (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ ∀ a, BUCoeff Q e o A B h p a →
      SameRow Q a o ∨ ¬ BPEven Q e o p a) := by
  obtain ⟨d,s,hd,_,ds,save⟩ := bcv_saving w hA hB mask nh
  have data := (bu_reading w hA hB mask).1
  refine bv_map (bv_join w (bv_keep ((bu_mask w hA hB).2 h mask).1 nh)
    (bcv_room w data hd ds save (rc_null am_refl))) ?_
  rintro p hp ⟨ph,b,r,hb,br,rp,small⟩
  refine ⟨ph,?_⟩
  intro a pa
  rcases hs_row_cases w a o with ao|na
  · exact .inl ao
  refine .inr ?_
  intro ev
  obtain ⟨x,hx,xb,sign⟩ := small a pa
  have px := bmag_lower w data hp.1 hp.2.1 hp.1 pa na ev ⟨hx,a,pa,sign⟩
  have bp := (ag_rows w am_refl am_refl ((rc_add_zero w am_refl).mp rp)).mp br
  exact read_no_back w ⟨e,count_one w,am_one_live w,bp⟩ (within_trans w px xb)

#print axioms bmag_lower
#print axioms bmag_primes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
