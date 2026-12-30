import AbcFanMany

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

/-- The coverage and lower bounds are unconditional. The last
    two equivalences isolate the remaining uniformity question. -/
def AbcFanLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ d F t p k l b, IntrinsicSum Q e e d → am_mul Q e o d d F →
    rpow_at Q e o d t p → rc_count Q e o k → (¬ SameRow Q k o) →
    IntrinsicSum Q k e l → IntrinsicSum Q l l b →
    ∃ j i, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ IntrinsicSum Q j e i ∧ am_mul Q e o p b i ∧
      ∀ J, rc_count Q e o J → Within Q e o j J →
        ∀ c, AbcEarlyHeight Q e o k c → AbcFanFamily Q e o d F p J c) ∧
  (∀ d F k l b B W j H, IntrinsicSum Q e e d → am_mul Q e o d d F →
    rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
    IntrinsicSum Q l l b → IntrinsicSum Q b b B → rc_count Q e o W → (¬ SameRow Q W o) →
    rc_count Q e o j → am_mul Q e o B W H → Smaller Q e o H j →
      ∃ t p, rpow_at Q e o d t p ∧ Smaller Q e o W p ∧
        ∀ c, AbcEarlyHeight Q e o k c → AbcFanMany Q e o d F j p W c) ∧
  (∃ d F k l b B h c, IntrinsicSum Q e e d ∧ am_mul Q e o d d F ∧ IntrinsicSum Q F e k ∧
    IntrinsicSum Q k e l ∧ IntrinsicSum Q l l b ∧ IntrinsicSum Q b b B ∧
    IntrinsicSum Q d e h ∧ am_mul Q e o h h c ∧
    ∀ W j H, rc_count Q e o W → (¬ SameRow Q W o) → rc_count Q e o j →
      am_mul Q e o B W H → Smaller Q e o H j →
      ∃ t p, rpow_at Q e o d t p ∧ Smaller Q e o W p ∧ AbcFanMany Q e o d F j p W c) ∧
  (AbcUniform Q e o ↔ AbcFanOmit Q e o) ∧ (AbcUniform Q e o ↔ AbcFanSparse Q e o)

theorem abc_fan_laws (w : rw_marked Q e o f M D P) : AbcFanLaws Q e o :=
  ⟨fun _ _ _ _ _ _ _ => abc_fan_force w,fun _ _ _ _ _ _ _ _ _ => abc_fan_all w,
    abc_fan_nine w,abc_fan_iff w⟩

#print axioms AbcFanLaws
#print axioms abc_fan_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
