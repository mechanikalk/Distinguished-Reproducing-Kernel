import BLongBalance
import BLongError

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

/-- This is the bound on the discrepancy itself. The magnitude
    scan is taken before the second scan, through the shorter side. -/
theorem blong_price (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (ha : rc_count Q e o a) (ar : IntrinsicSum Q a e r)
    (rr : am_mul Q e o r r n) (nt : am_mul Q e o n r t)
    (hl : rc_count Q e o l) (cover : BACovers Q e o r l)
    (read : BLongError Q e o G a r n l t E)
    (size : BOScan Q e o (BSmSize Q e o G) o r h)
    (ll : IntrinsicSum Q l l c) (nc : am_mul Q e o n c g)
    (gh : am_mul Q e o g h b) : Box Q e o E b := by
  obtain ⟨z,y,v',c',p,x,u,v,j,tail,scan,mean,ll',nl,cz,py',tv,xu,ve⟩ := read
  have cz' := am_move w cz ((an_group w).single ll' ll) am_refl am_refl
  obtain ⟨m,vm,box⟩ := blong_balance w data ha ar rr hl cover tail scan mean size
    ll nl nt nc cz' py' tv gh xu
  exact bo_box w ((an_group w).cancel vm ve am_refl) box

#print axioms blong_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
