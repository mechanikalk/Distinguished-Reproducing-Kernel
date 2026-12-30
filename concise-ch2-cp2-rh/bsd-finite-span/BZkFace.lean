import BZkRead
import BZkMark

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
variable {E₀ : X → Prop}

/-- One positive recovery tests all lists at the same endpoint.
    There is no separate assumption that the unmarked grid passed. -/
theorem bzk_face (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p) (wide : BCeWide Q e o r p)
    (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BZkRead Q e o r C (BZkMark Q e o A B m q v p n G) z ↔
      BZkRead Q e o r C (BUPoint Q e o A B) z ∧ BSqFace Q e o A B m q v p n G := by
  have mark := fun x y => bzk_mark (x:=x) (y:=y) w hr ar br mask path ij eight hp wide
    hf fe fy pv hn nn
  constructor
  · intro read
    obtain ⟨x,y,_,pair,hit⟩ := bzk_seed read
    exact ⟨bzk_extend w (bo_inside w) (fun a b ab h' => ((mark a b ab).mp h').1) read,
      ((mark x y pair).mp hit).2⟩
  rintro ⟨read,face⟩
  exact bzk_extend w (bo_inside w) (fun a b ab pt => (mark a b ab).mpr ⟨pt,face⟩) read

#print axioms bzk_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
