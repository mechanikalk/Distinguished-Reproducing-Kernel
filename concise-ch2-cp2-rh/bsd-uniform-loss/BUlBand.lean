import BUlApply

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

/-- The index d is fixed before the earlier layer. Each negative
    divisor must give the estimate with this same d in the cutoff. -/
def BUlBand (Q : X → X → Prop) (e o A B h i d : X) : Prop :=
  ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → Within Q e o j i →
    (∃ a y, rc_count Q e o a ∧ ¬ SameRow Q a o ∧ CountDvd Q e o a d ∧
      H a y ∧ Smaller Q e o y o) ∧
    ∀ q l, BUlWidth Q e o j q → rc_count Q e o l → ¬ SameRow Q l o →
      (∃ t, BUlAt Q e o h d q l t) ∧
      ∀ t m, BUlAt Q e o h d q l t → rc_count Q e o m → ¬ SameRow Q m o →
        Within Q e o t m →
        (∃ u v c, BClLoss Q e o H m u v c) ∧
        ∀ u v c k, BClLoss Q e o H m u v c → am_mul Q e o l m k → Within Q e o k c

theorem bul_band (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dx : G d x)
    (neg : Smaller Q e o x o) : BUlBand Q e o A B h i d := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bu_reading w hA hB mask).1
  intro j H earlier ji
  have down := bul_down w src path earlier ji hd nd dx neg
  refine ⟨down,?_⟩
  obtain ⟨a,y,ha,na,ad,ay,ny⟩ := down
  intro q l width hl nl
  have hq := (bul_layer w hA hB mask earlier width).1
  refine ⟨bul_at w hh hd hq hl,?_⟩
  intro t m cut hm nm tm
  refine ⟨bcl_exact w (bo_layer w src earlier).2 hm nm,?_⟩
  obtain ⟨s,small⟩ := bul_at w hh ha hq hl
  have st := bul_mono w hh ha hd (divisor_within w ha nd ad) hl small cut
  exact fun _ _ _ _ => bul_bound w hA hB mask nh earlier width ha na ay ny hl nl small hm nm
    (within_trans w st tm)

/-- Retain any already imposed cofinite prime test. The same prime
    supplies the index for all the preceding divisor passes. -/
theorem bul_thin (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o G) {U' : X → Prop} (good : BVOutside Q e o U')
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∃ p k d y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
      rpow_at Q e o p k d ∧ ¬ SameRow Q k o ∧ G d y ∧ Smaller Q e o y o ∧
      U' p ∧ BUlBand Q e o A B h i d := by
  obtain ⟨p,k,d,y,hp,pt,ph,pd,nk,dy,ny,hit⟩ :=
    bmd_negative w hA hB mask nh path thin good ht nt
  exact ⟨p,k,d,y,hp,pt,ph,pd,nk,dy,ny,hit,bul_band w hA hB mask nh path
    (bmo_count w hp.1 pd) (bmo_live w hp.2.1 pd) dy ny⟩

#print axioms BUlBand
#print axioms bul_band
#print axioms bul_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
