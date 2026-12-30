import RHSixPeriod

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- Equality is tested on contact rows, so aliases of a single phase
    cannot make the count appear larger. -/
def SixDistinct (Q : X → X → Prop) (e u y n x v : X) :=
  (¬ SameRow Q u e) ∧ (¬ SameRow Q y e) ∧ (¬ SameRow Q n e) ∧
  (¬ SameRow Q x e) ∧ (¬ SameRow Q v e) ∧ (¬ SameRow Q y u) ∧
  (¬ SameRow Q n u) ∧ (¬ SameRow Q x u) ∧ (¬ SameRow Q v u) ∧
  (¬ SameRow Q n y) ∧ (¬ SameRow Q x y) ∧ (¬ SameRow Q v y) ∧
  (¬ SameRow Q x n) ∧ (¬ SameRow Q v n) ∧ (¬ SameRow Q v x)

theorem sixth_distinct (w : rw_marked Q e o f M D P) (h : SixCounts Q e a b c d s)
    (pair : SixthPair Q e o u v) (neg : IntrinsicSum Q e n o)
    (ux : IntrinsicSum Q u x o) (vy : IntrinsicSum Q v y o) :
    SixDistinct Q e u y n x v := by
  obtain ⟨one,two,three,four,five,_,ne,ny,nn,nx,nv⟩ := sixth_cycle w pair h neg ux vy
  have ru := ad_axis w pair.2.2
  have nz : ¬ SameRow Q u o := fun z => am_one_live w ((am_zero w pair.2.2).mpr (.inl z))
  have shift {j k l m : X} (jk : am_mul Q e o u j k) (lm : am_mul Q e o u l m)
      (jl : ¬ SameRow Q j l) : ¬ SameRow Q k m := fun eq => jl ((am_cancel w nz jk lm).mpr eq)
  have eu := am_one_right w ru
  have uy := (rpow_step w one h.1).mp two
  have yn := (rpow_step w two h.2.1).mp three
  have nx' := (rpow_step w three h.2.2.1).mp four
  have xv := (rpow_step w four h.2.2.2.1).mp five
  have yu := shift uy eu ne
  have nu := shift yn eu ny
  have xu := shift nx' eu nn
  have ny' := shift yn uy yu
  have xy := shift nx' uy nu
  have xn := shift nx' yn ny'
  exact ⟨ne,ny,nn,nx,nv,yu,nu,xu,shift xv eu nx,ny',xy,shift xv uy xu,xn,
    shift xv yn xy,shift xv nx' xn⟩

theorem sixth_list (w : rw_marked Q e o f M D P)
    (pair : SixthPair Q e o u v) (neg : IntrinsicSum Q e n o)
    (ux : IntrinsicSum Q u x o) (vy : IntrinsicSum Q v y o) (z : X) :
    MuSix Q e o z ↔ SameRow Q z e ∨ SameRow Q z u ∨ SameRow Q z y ∨
      SameRow Q z n ∨ SameRow Q z x ∨ SameRow Q z v := by
  constructor
  · intro root
    rcases sixth_cases w pair neg root with he|hu|hy|hn|hx|hv
    · exact .inl he
    · exact .inr (.inl hu)
    · exact .inr (.inr (.inl (an_unique w hy vy)))
    · exact .inr (.inr (.inr (.inl hn)))
    · exact .inr (.inr (.inr (.inr (.inl (an_unique w hx ux)))))
    exact .inr (.inr (.inr (.inr (.inr hv))))
  have rn := ad_axis w (sign_unit w neg)
  have un : MuSix Q e o u := ⟨n,sixth_cube w pair neg,sign_unit w neg⟩
  have vn : MuSix Q e o v := ⟨n,sixth_cube w (sixth_reverse w pair) neg,sign_unit w neg⟩
  have en : MuSix Q e o e := ⟨e,⟨e,am_one_left,am_one_left⟩,am_one_left⟩
  have nn : MuSix Q e o n := ⟨n,⟨e,sign_unit w neg,am_one_right w rn⟩,sign_unit w neg⟩
  have trans {a : X} (root : MuSix Q e o a) (za : SameRow Q z a) : MuSix Q e o z := by
    obtain ⟨t,⟨i,aa,ai⟩,tt⟩ := root
    exact ⟨t,⟨i,am_move w aa (am_rev za) (am_rev za) am_refl,
      am_move w ai (am_rev za) am_refl am_refl⟩,tt⟩
  have negative {a b : X} (root : MuSix Q e o a) (ab : IntrinsicSum Q a b o) :
      MuSix Q e o b := by
    obtain ⟨t,cub,tt⟩ := root
    have nb := sign_mul w neg ab
    obtain ⟨p,np,_⟩ := am_total w rn t
    exact ⟨p,hs_cube_product w ⟨e,sign_unit w neg,am_one_right w rn⟩ cub nb np,
      rr_square_product w (sign_unit w neg) tt np am_one_left⟩
  rintro (he|hu|hy|hn|hx|hv)
  · exact trans en he
  · exact trans un hu
  · exact trans (negative vn vy) hy
  · exact trans nn hn
  · exact trans (negative un ux) hx
  exact trans vn hv

#print axioms SixDistinct
#print axioms sixth_distinct
#print axioms sixth_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
