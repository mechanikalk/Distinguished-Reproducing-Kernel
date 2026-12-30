import AbcSliceParts
import AbcSliceFirst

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

/-- Individual bounds on each z. The full root estimate at every
    positive exponent and for all multipliers is still open. -/
def AbcSliceLaws (Q : X → X → Prop) (e o : X) : Prop :=
  AbcSliceParts Q e o ∧
  (∃ d, IntrinsicSum Q e e d ∧ ∀ N, rc_count Q e o N → AbcSliceFirst Q e o d N) ∧
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ l i h, IntrinsicSum Q k e l ∧ IntrinsicSum Q l l i ∧ IntrinsicSum Q i e h ∧
      AbcSliceSavings Q e o k l h ∧ (∀ N, rc_count Q e o N → AbcSliceWideCount Q e o k l N) ∧
      ∀ s D', rc_count Q e o s → rc_count Q e o D' → (¬ SameRow Q D' o) →
        ∃ m p v V, am_mul Q e o h D' m ∧ am_mul Q e o s D' p ∧ IntrinsicSum Q p i v ∧
          IntrinsicSum Q v e V ∧ AbcSliceCount Q e o k l s m V

theorem abc_slice_laws (w : rw_marked Q e o f M D P) : AbcSliceLaws Q e o := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨I,four⟩ := plus d d
  obtain ⟨H,five⟩ := plus I e
  refine ⟨abc_slice_parts w,⟨d,two,fun _ hN => abc_slice_first w two hN
    (abc_slice_savings w (count_one w) (am_one_live w) two four five two three)
    (abc_slice_wide_count w (count_one w) (am_one_live w) two two four hN)⟩,?_⟩
  intro k hk nk
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨i,ll⟩ := plus l l
  obtain ⟨h,ih⟩ := plus i e
  exact ⟨l,i,h,kl,ll,ih,abc_slice_savings w hk nk kl ll ih two three,
    fun _ => abc_slice_wide_count w hk nk kl two four,fun _ _ => abc_slice_scales w hk kl ll ih two three⟩

#print axioms AbcSliceLaws
#print axioms abc_slice_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
