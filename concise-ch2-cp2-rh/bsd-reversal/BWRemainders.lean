import BWTwo
import BWRule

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
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Keep the local comparison before interpreting any infinite
    series. The last equality concerns all positive indices. -/
def BWRemainders (Q : X → X → Prop) (e o n q j k d c E F : X) : Prop :=
  (∀ x y R T U, rc_count Q e o x → rc_count Q e o y →
    IntrinsicSum Q x d R → am_mul Q e o j R T → am_mul Q e o k y U →
      BWMod Q e o n E F T U ∧
      (∀ p, CountPrime Q e o p → ¬ SameRow Q p n →
        (BWMod Q e o p E F T U ↔ BQPoint Q e o p c x y)) ∧
      ∀ p l a, rc_count Q e o p → ¬ SameRow Q p o → am_mul Q e o k k l →
        am_mul Q e o l p a → (BWMod Q e o a E F T U ↔ BQPoint Q e o p c x y)) ∧
  (BQCount Q e o n c q ∧ ∃ b, IntrinsicSum Q j e b ∧
    BWCount Q e o n d j k E F b ∧ ¬ SameRow Q b q) ∧
  (∀ p, CountPrime Q e o p → ¬ SameRow Q p n →
    (∀ t, BWHit Q e o p d j k E F t ↔ BQHit Q e o p c t) ∧
    ∀ N, BWCount Q e o p d j k E F N ↔ BQCount Q e o p c N) ∧
  (∀ I, BWRule Q e o n q d j k E F I ↔ BXRule Q e o c I) ∧
  ∀ x y, BXProduct Q e o c x y ↔ ∀ I, BWRule Q e o n q d j k E F I → I x y

theorem bw_remainders (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (counts : BYCounts Q e o i n q d c) :
    BWRemainders Q e o n q j k d c E F := by
  refine ⟨?_,⟨counts.1,bw_two w two en nn jn hd cube qd Ad aa he jf⟩,?_,bw_rule w two en nn jn hd cube qd Ad aa he jf,
    fun _ _ => bw_coefficient w two en nn jn hd cube qd Ad aa he jf counts⟩
  · intro x y R T U hx hy xr jr ky
    exact ⟨bw_blank w two en nn jn hd cube qd Ad aa he jf hx hy xr jr ky,
      fun _ hp pn => bw_local w two en nn jn hd cube qd Ad aa he jf hp pn hx hy xr jr ky,
      fun _ _ _ hp np kk lp => bw_scaled w two en nn jn hd cube qd Ad aa he jf hp np kk lp hx hy xr jr ky⟩
  intro p hp pn
  exact ⟨fun _ => bw_hit w two en nn jn hd cube qd Ad aa he jf hp pn,
    fun _ => bw_count w two en nn jn hd cube qd Ad aa he jf hp pn⟩

#print axioms BWRemainders
#print axioms bw_remainders
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
