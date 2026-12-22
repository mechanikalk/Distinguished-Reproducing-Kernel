import AbcFanScale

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

variable {A F L R : X}

/-- A selected square with an even first summand. The same first
    summand is m times an odd count in the selected decomposition. -/
def AbcFanMark (Q : X → X → Prop) (e o d j m c : X) : Prop :=
  rc_count Q e o c ∧ AbcEarlyHeight Q e o j c ∧
    (∃ z, rc_count Q e o z ∧ am_mul Q e o z z c) ∧
    ∃ a b s, AbcFirstPoint Q e o d j a b c ∧ rc_count Q e o s ∧
      (¬ CountDvd Q e o d s) ∧ am_mul Q e o m s a

/-- Every lift of the residue of u from l to m is seen on the
    same interval, with the same index and prescribed first factor. -/
def AbcFanCover (Q : X → X → Prop) (e o d j l m u v : X) : Prop :=
  AbcEarlyHeight Q e o j u ∧
  ∀ y, CongruentCount Q e o l u y →
    ∃ x, AbcFanMark Q e o d j m x ∧ Within Q e o u x ∧ Within Q e o x v ∧
      CongruentCount Q e o m x y

/-- The degree p fixes both moduli and the change of index.
    The first summand is r times an odd count, with four dividing r. -/
def AbcFanRun (Q : X → X → Prop) (e o d F p k j : X) : Prop :=
  ∀ a b c r s z l m u v, AbcFirstPoint Q e o d k a b c →
    (∃ x, rc_count Q e o x ∧ am_mul Q e o x x c) →
    rc_count Q e o r → (¬ SameRow Q r o) → CountDvd Q e o F r →
    rc_count Q e o s → (¬ CountDvd Q e o d s) → am_mul Q e o r s a →
    rc_count Q e o z → AbcFirstRoom Q e o c z →
    am_mul Q e o p r l → am_mul Q e o p l m →
    rpow_at Q e o c p u → rpow_at Q e o z p v →
    AbcFanCover Q e o d j l m u v

theorem abc_fan_unit (w : rw_marked Q e o f M D P)
    (pe : SameRow Q p e) (hk : rc_count Q e o k) : AbcFanRun Q e o d F p k k := by
  intro a b c r s z l m u v hit sq hr nr _ hs os rs hz room pr pl cp zp
  have copy := hit
  obtain ⟨_,_,_,point,_⟩ := copy
  have hc := (abc_positive w point).1
  have hu := abc_power_count w hc cp
  have uc := rpow_congr w cp (rpow_one w (cd_axis w hc)) am_refl pe
  have vz := rpow_congr w zp (rpow_one w (cd_axis w hz)) am_refl pe
  have lr := am_congr w pr am_one_left pe am_refl
  have ml := am_congr w pl am_one_left pe am_refl
  have hm := count_move w hr (am_rev (am_trans ml lr))
  have nm : ¬ SameRow Q m o := fun mo => nr (am_trans (am_rev (am_trans ml lr)) mo)
  have picked := abc_first_pick w hk hit
  refine ⟨abc_quiet_move w hc hu (am_rev uc) picked,?_⟩
  intro y uy
  have mark : AbcFanMark Q e o d k m c :=
    ⟨hc,picked,sq,a,b,s,hit,hs,os,am_move w rs (am_rev (am_trans ml lr)) am_refl am_refl⟩
  have cv := within_trans w (abc_first_room_le w hc room)
    (show Within Q e o z v from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev vz)⟩)
  refine ⟨c,mark,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uc⟩,cv,?_⟩
  exact residue_trans w hm (residue_of_row w hm nm hc (am_rev uc))
    (crt_restrict w hm nm (cd_move w (cd_self w hm) am_refl ml) uy)

#print axioms AbcFanMark
#print axioms AbcFanCover
#print axioms AbcFanRun
#print axioms abc_fan_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
