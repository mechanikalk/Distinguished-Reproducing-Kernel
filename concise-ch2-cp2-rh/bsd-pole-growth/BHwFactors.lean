import BHwCross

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

/-- Already the existing coprime factor test suffices to rule out
    treating the remaining reading as freely adjustable prime data. -/
theorem bhw_factors (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BBFactors Q e o (BHwCut Q e o A B h d i G) ↔ ¬ BUIndependent Q e o A B e := by
  constructor
  · intro fac ind
    obtain ⟨p,k,q,z,y,v,hp,hk,miss,pk,cut,_,ky,_,qv,bad⟩ :=
      (bhw_product w hA hB mask nh two prime path).mp ind
    exact bad (fac p e p k q z y v hp (rpow_one w (cd_axis w hp.1)) hk miss pk cut ky qv)
  intro none
  have data := (bu_reading w hA hB mask).1
  have src := (bo_layer w data path).2
  have refl : ∀ {F : X → X → Prop}, BOData Q e o F → BOAgree Q e o F F :=
    fun ready p x y hp np => ready.2.2 p p x y hp np am_refl
  have same := (bhw_rigid w hA hB mask nh two prime path hA hB mask path).mpr
    ⟨am_refl,refl data,refl src,none⟩
  have back : ∀ p x, BHwCut Q e o A B h d i G p x → ∃ y, G p y ∧ SameRow Q y x := by
    intro p x cut
    rcases cut with yes|no
    · have hp := yes.1.1
      obtain ⟨y,py⟩ := src.1 p hp.1 hp.2.1
      exact ⟨y,py,am_rev (same p x y hp.1 hp.2.1 (.inl yes) py)⟩
    exact no.2
  intro p a b k q z y v hp pow hk miss bk bz ky qv
  obtain ⟨x,bx,xz⟩ := back b z bz
  obtain ⟨u,ku,uy⟩ := back k y ky
  obtain ⟨t,qt,tv⟩ := back q v qv
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  exact am_move w (fac p a b k q x u t hp pow hk miss bk bx ku qt) xz uy tv

#print axioms bhw_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
