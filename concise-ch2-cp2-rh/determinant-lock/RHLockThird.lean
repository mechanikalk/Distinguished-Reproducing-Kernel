import RHLockAxis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f n u v x y z : X}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:70 " *ᵣ " => TracePivot.mul

/-- Negating a cube root of one gives a cube root of minus one.
    The existing odd-root classification then gives all three rows. -/
theorem third_rows (w : rw_marked Q e o f M D P) (pair : SixthPair Q e o u v)
    (neg : IntrinsicSum Q e n o) (ux : IntrinsicSum Q u x o) (vy : IntrinsicSum Q v y o)
    (cz : hs_cube Q e o z e) :
    SameRow Q z e ∨ SameRow Q z x ∨ SameRow Q z y := by
  obtain ⟨t,zt⟩ := (an_group w).reversible.onto z o
  have nn := sign_unit w neg
  have ne := am_one_right w (ad_axis w nn)
  have ct := hs_cube_product w ⟨e,nn,ne⟩ cz (sign_mul w neg zt) ne
  have back {a b : X} (ta : SameRow Q t a) (ab : IntrinsicSum Q a b o) :
      SameRow Q z b :=
    an_unique w (an_swap w ((ag_rows w am_refl ta am_refl).mp zt)) ab
  rcases sixth_odd w pair neg ct with tn | tu | tv
  · exact .inl (back tn (an_swap w neg))
  · exact .inr (.inl (back tu ux))
  exact .inr (.inr (back tv vy))

/-- The two nonidentity cube roots come from the negative rows of
    the sixth-root pair. They are inverse, distinct and sum to minus one. -/
theorem third_points (w : rw_marked Q e o f M D P) :
    ∃ a b : Scalar w, (a *ᵣ a ≐ b) ∧ (b *ᵣ b ≐ a) ∧ (a *ᵣ b ≐ unit w) ∧
      (a +ᵣ b +ᵣ unit w ≐ zero w) ∧ (¬ a ≐ unit w) ∧ (¬ b ≐ unit w) ∧
      (¬ a ≐ b) ∧ (∀ c : Scalar w, cube (recovered w) c ≐ unit w →
        c ≐ unit w ∨ c ≐ a ∨ c ≐ b) := by
  obtain ⟨u,v,pair⟩ := sixth_pair w
  have g := an_group w
  obtain ⟨n,neg⟩ := g.reversible.onto e o
  obtain ⟨x,ux⟩ := g.reversible.onto u o
  obtain ⟨y,vy⟩ := g.reversible.onto v o
  have nn := sign_unit w neg
  have nu := sign_mul w neg ux
  have nv := sign_mul w neg vy
  have xx := rr_square_product w nn (sixth_square w pair vy) nu am_one_left
  have yy := rr_square_product w nn (sixth_square w (sixth_reverse w pair) ux) nv am_one_left
  have xy := aq_quad w nn pair.2.2 nu nv am_one_left
  obtain ⟨d,sum⟩ := g.reversible.toProbeSum.total x y
  have de := an_swap w (raq_neg_add w ux vy pair.2.1 sum)
  obtain ⟨_,_,_,_,_,counts⟩ := six_counts w
  obtain ⟨_,ny,_,nx,_,_,_,_,_,_,nxy,_⟩ := sixth_distinct w counts pair neg ux vy
  let a := lit w x (ad_axis w xx)
  let b := lit w y (ad_axis w yy)
  have ax : a.name x := rfl
  have by' : b.name y := rfl
  have one := unit_rep w
  refine ⟨a,b,witness (times ax ax xx) by' am_refl,witness (times by' by' yy) ax am_refl,
    witness (times ax by' xy) one am_refl,
    witness (plus (plus ax by' sum) one de) (zero_rep w) am_refl,
    fun h => nx (h x e ax one),fun h => ny (h y e by' one),fun h => nxy (h x y ax by'),?_⟩
  intro c hc
  obtain ⟨z,hz⟩ := c.total
  obtain ⟨k,zz,_⟩ := am_total w (c.axis hz) z
  obtain ⟨t,zk,_⟩ := am_total w (c.axis hz) k
  have te := hc t e (times hz (times hz hz zz) zk) one
  have cz : hs_cube Q e o z e := ⟨k,zz,am_move w zk am_refl am_refl te⟩
  rcases third_rows w pair neg ux vy cz with he | hx | hy
  · exact .inl (witness hz one he)
  · exact .inr (.inl (witness hz ax hx))
  exact .inr (.inr (witness hz by' hy))

#print axioms third_rows
#print axioms third_points
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
