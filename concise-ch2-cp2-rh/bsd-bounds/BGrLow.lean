import BGrLinear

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

/-- On an interval ending by 2n the signed entries are at least
    -2mKn, for either sign of the magnification. -/
theorem bgr_low (w : rw_marked Q e o f M D P)
    (hK : rc_count Q e o E) (linear : BGrLinear Q e o E G)
    (hm : rc_count Q e o m) (km : SameRow Q k m ∨ IntrinsicSum Q m k o)
    (mk : am_mul Q e o m E a) (at' : am_mul Q e o a t c)
    (hb : rc_count Q e o b) (lt : Within Q e o l t) :
    ∀ i f z, rc_count Q e o i → Smaller Q e o b i → Within Q e o i l →
      G i f → am_mul Q e o k f z → ∀ z₁, IntrinsicSum Q z c z₁ →
      Within Q e o o z₁ := by
  rintro i x z hi ⟨j,hj,nj,bj⟩ il ix kx z₁ zc
  have ni := fun io => nj (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hj)
    ((ag_rows w am_refl am_refl io).mp bj)).2
  obtain ⟨y,_,ki⟩ := cd_mul w hK hi
  have sign : Box Q e o k m := ⟨m,hm,bo_inside w,km⟩
  obtain ⟨q,_,ai⟩ := cd_mul w (count_mul w hm hK mk) hi
  have box := bq_box_mul w sign (linear i x y hi ni ix ki) kx (bhc_assoc w mk ki ai)
  obtain ⟨r,zr⟩ := (an_group w).reversible.onto z o
  exact bds_harmonic_add w (bo_inside w) (within_trans w (bk_upper w (be_neg w zr box))
    (be_mono w (count_mul w hm hK mk) (within_trans w il lt) ai at')) zr zc

#print axioms bgr_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
