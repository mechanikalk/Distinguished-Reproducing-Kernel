import BOrRange
import BOrSigns
import BOrLoss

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

/-- A fixed nonintegral ordinate and its negative give two losses
    on the same original column. Both clear any prescribed threshold
    simultaneously outside one finite exception. -/
theorem bor_pair (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i F)
    (pt : BUPoint Q e o A B x y) (fresh : BVFresh Q F x)
    (ny : ¬ Whole Q e o y) (neg : IntrinsicSum Q y z o) :
    ∀ d, rc_count Q e o d → BVOutside Q e o (fun p =>
      ∃ b r a l m t u, Within Q e o d b ∧ Within Q e o d r ∧ IntrinsicSum Q b r p ∧
        IntrinsicSum Q l e t ∧ IntrinsicSum Q m e u ∧
        BVCell Q e o p x y t ∧ BVCell Q e o p x z u ∧ ¬ SameRow Q t u ∧
        BOrLoss Q e o A B h F G b p a l ∧ BOrLoss Q e o A B h F G r p a m) := by
  intro d hd
  have rev := bcu_reverse w pt neg
  have nz : ¬ Whole Q e o z := fun hz => ny (whole_neg w hz (an_swap w neg))
  have bounds := bv_join w (bor_range w pt.2.1 ny hd) (bor_range w rev.2.1 nz hd)
  have signs := bor_signs w hA hB list pt fresh (fun yo => ny (.inl (rc_null yo))) neg
  have cols := bv_join w (bsp_marked w hA hB mask nh path list) (bv_avoid w list pt.1 fresh)
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  refine bv_map (bv_join w signs (bv_join w bounds cols)) ?_
  rintro p hp ⟨both,⟨left,right⟩,col,miss⟩
  obtain ⟨_,_,_,_,_,_,t,u,l,m,a,b,r,_,_,_,_,_,_,_,_,_,yt,zu,diff,
    lt,mu,div,alt,br,bp,rp,yb,zr⟩ := both
  exact ⟨b,r,a,l,m,t,u,left b div.1 yb,right r alt.1 zr,br,lt,mu,yt,zu,diff,
    bor_loss w data one hp col lt div bp ⟨bv_hit w hA hB hp pt yt,miss y t yt⟩,
    bor_loss w data one hp col mu alt rp ⟨bv_hit w hA hB hp rev zu,miss z u zu⟩⟩

#print axioms bor_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
