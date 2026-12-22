import AbcWindowClock
import AbcWindowProduct
import AbcWindowSplit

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

variable {H A B : X}

/-- Keep all prime powers on the side where they are first detected.
    This divisibility description does not refer to a cutoff or a period. -/
def AbcWindowParts (Q : X → X → Prop) (e o n s A B : X) : Prop :=
  rc_count Q e o A ∧ rc_count Q e o B ∧ am_mul Q e o A B n ∧ CountCoprime Q e o A B ∧
    ∀ i, rc_count Q e o i → CountDvd Q e o i n →
      (CountDvd Q e o i A ↔ AbcSmooth Q e o s i) ∧
      (CountDvd Q e o i B ↔ CountCoprime Q e o i s)

theorem abc_window_parts_unique (w : rw_marked Q e o f M D P)
    (left : AbcWindowParts Q e o n s A B) (right : AbcWindowParts Q e o n s a b) :
    SameRow Q A a ∧ SameRow Q B b := by
  obtain ⟨hA,hB,AB,_,first⟩ := left
  obtain ⟨ha,hb,ab,_,last⟩ := right
  have An : CountDvd Q e o A n := ⟨B,hB,AB⟩
  have Bn : CountDvd Q e o B n := ⟨A,hA,aq_comm w AB (cd_axis w hB)⟩
  have an' : CountDvd Q e o a n := ⟨b,hb,ab⟩
  have bn : CountDvd Q e o b n := ⟨a,ha,aq_comm w ab (cd_axis w hb)⟩
  exact ⟨cd_antisymm w
    ((last A hA An).1.mpr ((first A hA An).1.mp (cd_self w hA)))
    ((first a ha an').1.mpr ((last a ha an').1.mp (cd_self w ha))),
    cd_antisymm w
    ((last B hB Bn).2.mpr ((first B hB Bn).2.mp (cd_self w hB)))
    ((first b hb bn).2.mpr ((last b hb bn).2.mp (cd_self w hb)))⟩

theorem abc_window_parts (w : rw_marked Q e o f M D P)
    (clock : AbcWindow Q e o H t)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nH : Within Q e o n H)
    (hs : rc_count Q e o s) (sx : rpow_at Q e o s t x)
    (hy : rc_count Q e o y) (yx : IntrinsicSum Q e y x)
    (gx : CountGCD Q e o x n A) (gy : CountGCD Q e o y n B) :
    AbcWindowParts Q e o n s A B := by
  have hx := abc_power_count w hs sx
  obtain ⟨z,_,xy⟩ := cd_mul w hx hy
  have nz := abc_window_product w clock.2.2.2 clock.2.2.1 hn nn nH hs sx hy yx xy
  obtain ⟨AB,cop⟩ := abc_window_split w hn hy yx xy nz gx gy
  refine ⟨gx.1,gy.1,AB,cop,?_⟩
  intro i hi iv
  have ni : ¬ SameRow Q i o := by
    obtain ⟨_,_,ij⟩ := iv
    exact fun io => nn ((am_zero w ij).mpr (.inl io))
  have iH := within_trans w (divisor_within w hi nn iv) nH
  obtain ⟨r,rad⟩ := abc_radical_exists w hi ni
  have hit := (abc_window_zero w hi ni (within_trans w iH clock.2.2.1) hs sx rad).trans (rad.2 s hs)
  have unit := abc_window_unit w clock.2.2.2 hi ni iH hs sx yx hy clock.2.1
  refine ⟨⟨?_,?_⟩,⟨fun iB => unit.mp (cd_trans w iB gy.2.1),
    fun cp => count_greatest w gy hi (unit.mpr cp) iv⟩⟩
  · intro iA
    have all := hit.mp (cd_trans w iA gx.2.1)
    exact ⟨hi,ni,fun p hp => all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp)⟩
  intro smooth
  exact count_greatest w gx hi (hit.mpr
    (fun p hp np cover => smooth.2.2 p ((count_image_prime w hp np).mpr cover))) iv

#print axioms AbcWindowParts
#print axioms abc_window_parts_unique
#print axioms abc_window_parts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
