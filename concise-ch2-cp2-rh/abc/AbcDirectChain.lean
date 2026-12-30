import AbcDirectData
import AbcDirectApart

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

variable {D' X' Y Z M' S Q' U V W : X}

/-- At a multiple of a degree, every repetition detected at the
    earlier degree still occurs, with its full multiplicity. -/
theorem abc_direct_chain (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (nD : ¬ SameRow Q D' o)
    (first : AbcDirectData Q e o a b c d x y z m s q U)
    (last : AbcDirectData Q e o a b c D' X' Y Z M' S Q' V)
    (dD : CountDvd Q e o d D') : CountDvd Q e o U V := by
  obtain ⟨k,hk,dk⟩ := dD
  have nk : ¬ SameRow Q k o := fun ko => nD ((am_zero w dk).mpr (.inr ko))
  obtain ⟨A,B,C,_,_,_,W,step,out,_⟩ := abc_direct_data w first.2.1 hk nk
  obtain ⟨T,_,UW⟩ := cd_mul w first.1.2.2.2.1 step.2.2.2.1
  have together := abc_direct_compose w first.2.1.2.2.2.1 first.1 step dk UW
  have TV := (abc_direct_unique w base.2.2.2.1 out.2.2.2.1 together last.1).2.2.2
  exact ⟨W,step.2.2.2.1,am_move w UW am_refl am_refl TV⟩

/-- Distinct prime degrees missing the same gap have disjoint
    repetitions. Consequently their product divides any multiplier
    from a common multiple of the two degrees. -/
theorem abc_direct_pair (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (hd : CountPrime Q e o d)
    (hD : CountPrime Q e o D') (ne : ¬ SameRow Q d D') (db : ¬ CountDvd Q e o d b)
    (first : AbcDirectData Q e o a b c d x y z m s q U)
    (other : AbcDirectData Q e o a b c D' X' Y Z M' S Q' V) :
    CountCoprime Q e o q Q' ∧ CountCoprime Q e o U V ∧
      ∀ l i j k g h t W T, (¬ SameRow Q l o) → CountDvd Q e o d l → CountDvd Q e o D' l →
        AbcDirectData Q e o a b c l i j k g h t W →
        am_mul Q e o U V T → CountDvd Q e o T W := by
  have apart := abc_direct_apart w base first.2.1 other.2.1 hd hD ne db
    first.1.1 first.1.2.1 other.1.1 other.1.2.1 first.2.2.1 other.2.2.1 first.2.2.2 other.2.2.2
  have Uq := abc_direct_dvd w base hd.2.1 first
  have VQ := abc_direct_dvd w base hD.2.1 other
  have cop : CountCoprime Q e o U V :=
    fun i hi iu iv => apart i hi (cd_trans w iu Uq) (cd_trans w iv VQ)
  refine ⟨apart,cop,?_⟩
  intro l i j k g h t W T nl dl Dl last UV
  exact crt_product_dvd w first.1.2.2.2.1 other.1.2.2.2.1 UV cop
    (abc_direct_chain w base nl first last dl) (abc_direct_chain w base nl other last Dl)

#print axioms abc_direct_chain
#print axioms abc_direct_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
