import BHqReturn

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

/-- A common divisor test retains the pointwise sum of the signed entries. -/
theorem bpg_div_add (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G) (_dst : BOData Q e o H)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z) :
    ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      BODiv Q e o F n x → BODiv Q e o G n y → BODiv Q e o H n z →
      IntrinsicSum Q x y z := by
  intro n x y z _ _ left right last
  exact bsp_diff_scan (F:=H) (d:=n) (n:=n) w mid src
    (fun i c b a hi ni hc gb fa => add i a b c hi ni fa gb hc) last right left

/-- The same addition holds through each ordinary scan, including the empty scan. -/
theorem bpg_scan_add (w : rw_marked Q e o f M D P)
    (_src : BOData Q e o F) (mid : BOData Q e o G) (dst : BOData Q e o H)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z) :
    ∀ n x y z, rc_count Q e o n →
      BOScan Q e o F o n x → BOScan Q e o G o n y → BOScan Q e o H o n z →
      IntrinsicSum Q x y z := by
  intro n x y z _ left right last
  exact bk_sum (F:=F) w mid dst add left right last

/-- Two successive ordinary scans preserve addition at the same cutoff. -/
theorem bpg_total_add (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G) (dst : BOData Q e o H)
    (add : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → IntrinsicSum Q x y z) :
    ∀ n x y z, rc_count Q e o n →
      BOTotal Q e o F n x → BOTotal Q e o G n y → BOTotal Q e o H n z →
      IntrinsicSum Q x y z :=
  bpg_scan_add w (bo_sum_data w src) (bo_sum_data w mid) (bo_sum_data w dst)
    (fun n x y z hn _ => bpg_scan_add w src mid dst add n x y z hn)

#print axioms bpg_div_add
#print axioms bpg_scan_add
#print axioms bpg_total_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
