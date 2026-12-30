import BInOdd
import BInLayerClear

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- A nonzero residue at the chosen scale cannot be even after
    odd clearing. Multiply by the inverse already supplied at that scale. -/
theorem bin_unit_at (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (hk : Whole Q e o k) (rx : ZRational Q e o x)
    (tx : BPoAt Q e o n k x) (kx : am_mul Q e o k x u) :
    ¬ BPoMultiple Q e o n n u := by
  obtain ⟨v,V,cv,kv,Vx⟩ := bpo_invert w prime hk rx tx
  have rv := zr_axis w (bpo_rational w prime cv)
  have vu := bhc_assoc w (aq_comm w kv rv) kx Vx
  exact fun even => bpo_no_unit w
    (bpo_multiple_mul w prime even cv (aq_comm w vu (am_closed w kx (zr_axis w rx))))

/-- At the same exact power, k(x+y) is even. Its product with
    1/(k²xy) is the scaled sum used in the symmetric line calculation. -/
theorem bin_layer_sum (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hk : Whole Q e o k) (rx : ZRational Q e o x) (ry : ZRational Q e o y)
    (tx : BPoAt Q e o n k x) (ty : BPoAt Q e o n k y)
    (kx : am_mul Q e o k x u) (ky : am_mul Q e o k y v)
    (cu : BPoClear Q e o n u) (cv : BPoClear Q e o n v)
    (xy : IntrinsicSum Q x y s) (cp : BPoClear Q e o n p)
    (kp : am_mul Q e o k p d) (ds : am_mul Q e o d s a) :
    BPoMultiple Q e o n n a := by
  obtain ⟨t,ks,_⟩ := am_total w (ad_axis w kx) s
  have uv := ag_distrib w xy kx ky ks
  have even := bin_odd_add w two prime cu cv (bin_unit_at w prime hk rx tx kx)
    (bin_unit_at w prime hk ry ty ky) uv
  have pt := bhc_assoc w (aq_comm w kp (zr_axis w (bpo_rational w prime cp))) ks ds
  exact bpo_multiple_mul w prime even cp
    (aq_comm w pt (am_closed w ks (an_sum_axis w (zr_axis w rx) (zr_axis w ry) xy)))

#print axioms bin_unit_at
#print axioms bin_layer_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
