import BLfReturn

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

/-- Doubling the input before the common scaling quadruples its square. -/
theorem bmag_double (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (hx : rc_count Q e o x) (ht : rc_count Q e o t)
    (xx : IntrinsicSum Q x x y) (tx : am_mul Q e o t x i)
    (ty : am_mul Q e o t y j) (ii : am_mul Q e o i i m)
    (jj : am_mul Q e o j j n) : am_mul Q e o q m n := by
  have hi := count_mul w ht hx tx
  have pi := packet_commute w tx ((ri_double w two).mpr xx) ty
  obtain ⟨u,_,pm⟩ := cd_mul w (rc_succ (count_one w) two) (count_mul w hi hi ii)
  exact am_compose w four pm (bhc_assoc w pi (packet_commute w pi ii pm) jj)

/-- Cancel a common positive input in x l ≤ (x + x) d, then
    double both sides of the resulting comparison. -/
theorem bmag_rise (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hl : rc_count Q e o l) (hd : rc_count Q e o d)
    (xx : IntrinsicSum Q x x y) (xl : am_mul Q e o x l a)
    (yd : am_mul Q e o y d b) (ab : Within Q e o a b)
    (four : am_mul Q e o p p q) (qd : am_mul Q e o q d z)
    (ll : IntrinsicSum Q l l r) : Within Q e o r z := by
  have hp := rc_succ (count_one w) two
  obtain ⟨u,hu,pd⟩ := cd_mul w hp hd
  have xp := aq_comm w ((ri_double w two).mpr xx) (cd_axis w hx)
  have lu := be_order w hx nx hl hu xl (bhc_assoc w xp pd yd) ab
  exact be_mono w hp lu ((ri_double w two).mpr ll) (bhc_assoc w four pd qd)

#print axioms bmag_double
#print axioms bmag_rise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
