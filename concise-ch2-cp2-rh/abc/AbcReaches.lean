import AbcAccept
import AbcEventual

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

variable {A B C : X → Prop}

/-- Ask if repeatedly applying one multiplier ever gives a joint
    reading of the unit gap. The exponent may depend on the multiplier. -/
def AbcReaches (Q : X → X → Prop) (e o a b : X) (A B C : X → Prop) (s : X) : Prop :=
  ∃ j x, rpow_at Q e o s j x ∧ AbcAccept Q e o a b A B C x e

theorem abc_accept_unit (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) :
    AbcAccept Q e o a b A B C s e ↔ CountDvd Q e o n s :=
  abc_accept_iff w point ia ib ic hs (count_one w) (am_one_right w (cd_axis w hs))

/-- The simultaneous readings on all iterates yield the very same
    image as the immediate images of the original product. -/
theorem abc_reaches_iff (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) :
    AbcReaches Q e o a b A B C s ↔ CountDvd Q e o r s := by
  obtain ⟨_,_,hn,nn,_⟩ := abc_positive w point
  refine Iff.trans ?_ (abc_eventual_iff w hn nn point.2.2.2.2.2.2.2 hs)
  constructor
  · rintro ⟨j,x,sj,hit⟩
    exact ⟨j,x,sj,(abc_accept_unit w point ia ib ic (abc_power_count w hs sj)).mp hit⟩
  rintro ⟨j,x,sj,nx⟩
  exact ⟨j,x,sj,(abc_accept_unit w point ia ib ic (abc_power_count w hs sj)).mpr nx⟩

/-- The least positive multiplier is forced by the unit test.
    No minimality condition is imposed on a probe or its exponent. -/
theorem abc_reaches_least (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) :
    (AbcReaches Q e o a b A B C s ∧
      ∀ t, rc_count Q e o t → (¬ SameRow Q t o) →
        AbcReaches Q e o a b A B C t → Within Q e o s t) ↔ SameRow Q s r := by
  obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
  have rr := cd_self w hr
  constructor
  · rintro ⟨hit,least⟩
    have rs := (abc_reaches_iff w point ia ib ic hs).mp hit
    exact count_bound_antisymm w (least r hr nr ((abc_reaches_iff w point ia ib ic hr).mpr rr))
      (divisor_within w hr ns rs)
  intro sr
  refine ⟨(abc_reaches_iff w point ia ib ic hs).mpr (cd_move w rr am_refl (am_rev sr)),?_⟩
  intro t ht nt hit
  exact divisor_within w hs nt
    (cd_move w ((abc_reaches_iff w point ia ib ic ht).mp hit) (am_rev sr) am_refl)

/-- A single exponent works simultaneously for all eventual
    multipliers exactly when it covers every prime multiplicity.
    If it fails, the radical itself witnesses the failure. -/
theorem abc_reaches_at (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ia : AbcImage Q e o a A) (ib : AbcImage Q e o b B) (ic : AbcImage Q e o c C)
    (hj : rc_count Q e o j) :
    AbcCap Q e o n j ↔
      ∀ s x, rc_count Q e o s → rpow_at Q e o s j x →
        (AbcReaches Q e o a b A B C s ↔ AbcAccept Q e o a b A B C x e) := by
  obtain ⟨_,_,hn,nn,hr,nr,_⟩ := abc_positive w point
  obtain ⟨z,rj,hz,_⟩ := abc_power w hr nr hj
  have cap := abc_cap_iff w hn nn point.2.2.2.2.2.2.2 rj
  constructor
  · intro ok s x hs sx
    refine ⟨?_,fun hit => ⟨j,x,sx,hit⟩⟩
    intro reach
    have rs := (abc_reaches_iff w point ia ib ic hs).mp reach
    exact (abc_accept_unit w point ia ib ic (abc_power_count w hs sx)).mpr
      (cd_trans w (cap.mp ok) (abc_dvd_power w rs rj sx))
  intro all
  have reach := (abc_reaches_iff w point ia ib ic hr).mpr (cd_self w hr)
  exact cap.mpr ((abc_accept_unit w point ia ib ic hz).mp ((all r z hr rj).mp reach))

#print axioms AbcReaches
#print axioms abc_accept_unit
#print axioms abc_reaches_iff
#print axioms abc_reaches_least
#print axioms abc_reaches_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
