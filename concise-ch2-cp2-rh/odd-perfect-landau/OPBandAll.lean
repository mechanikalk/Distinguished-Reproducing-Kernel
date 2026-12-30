import OPOffSingle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- In every removal order the band product is positive, contains each
    positive row through the endpoint and avoids every larger prime. -/
theorem op_band_all (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o (OPResidueBand Q e o m) m a) :
    (¬ SameRow Q a o) ∧
    (∀ d, rc_count Q e o d → (¬ SameRow Q d o) → Within Q e o d m → CountDvd Q e o d a) ∧
    ∀ p, CountPrime Q e o p → Smaller Q e o m p → ¬ CountDvd Q e o p a := by
  have safe : (¬ SameRow Q a o) ∧
      ∀ p, CountPrime Q e o p → Smaller Q e o m p → ¬ CountDvd Q e o p a := by
    refine op_row_induct prod (fun U _ x =>
      (∀ d, U d → OPResidueBand Q e o m d) → (¬ SameRow Q x o) ∧
      ∀ p, CountPrime Q e o p → Smaller Q e o m p → ¬ CountDvd Q e o p x)
      ?_ ?_ (fun _ hit => hit)
    · intro U i x _ _ xe _
      refine ⟨fun xo => am_one_live w (am_trans (am_rev xe) xo),?_⟩
      intro p hp _ px
      obtain ⟨v,hv,pv⟩ := cd_move w px am_refl xe
      exact hp.2.2.1 (factor_one w hp.1 hv pv).1
    intro U V d i j x y hit hd drop rest ih _ dx sub
    obtain ⟨nx,avoid⟩ := ih (fun t vt => sub t ((drop t).mp vt).1)
    have band := sub d hit
    refine ⟨aq_live w dx band.2.1 nx,?_⟩
    intro p hp mp py
    have miss : ¬ CountDvd Q e o p d := fun pd =>
      read_no_back w mp (within_trans w (divisor_within w hp.1 band.2.1 pd) band.2.2)
    exact avoid p hp mp ((count_euclid w hp hd (op_row_counts w rest).2 dx py).resolve_left miss)
  refine ⟨safe.1,?_,safe.2⟩
  intro d hd nd dm
  have hit : OPResidueBand Q e o m d := ⟨hd,nd,dm⟩
  obtain ⟨T,i,x,_,rest,_,dx⟩ := op_row_strip w prod hit hd
  exact ⟨x,(op_row_counts w rest).2,dx⟩

#print axioms op_band_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
