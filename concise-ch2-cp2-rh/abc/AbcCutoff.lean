import AbcMotion
import AbcGapSize
import AbcFourth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B C : X → Prop}

/-- The common output of the second application has no positive
    accepted gap inside both original summands. -/
def AbcGapOutside (Q : X → X → Prop) (e o a b : X) (A B C : X → Prop) (z : X) : Prop :=
  ∀ g, rc_count Q e o g → (¬ SameRow Q g o) → AbcAccept Q e o a b A B C z g →
    Smaller Q e o a g ∨ Smaller Q e o b g

/-- The generator is an actual accepted gap. Testing just that
    generator decides the condition on every positive gap. -/
theorem abc_outside_iff (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (image : AbcAcceptsImage Q e o a b A B C z u) :
    AbcGapOutside Q e o a b A B C z ↔ Smaller Q e o a u ∨ Smaller Q e o b u := by
  refine ⟨fun outside => outside u hu nu ((image u hu).mpr (cd_self w hu)),?_⟩
  intro side g hg ng hit
  have ug := divisor_within w hu ng ((image g hg).mp hit)
  exact side.elim
    (fun au => .inl ((abc_order w hg ha).resolve_left
      (fun ga => read_no_back w au (within_trans w ug ga))))
    (fun bu => .inr ((abc_order w hg hb).resolve_left
      (fun gb => read_no_back w bu (within_trans w ug gb))))

/-- Raise c² ≤ 2s² to k+1. In an exception the right side is
    strictly below 2^(k+1) (c^k)². Cancel the common positive square. -/
theorem abc_square_cutoff (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (two : IntrinsicSum Q e e d) (cc : am_mul Q e o c c u)
    (ss : am_mul Q e o s s v) (dv : am_mul Q e o d v t)
    (ut : Within Q e o u t) (kl : IntrinsicSum Q k e l)
    (ck : rpow_at Q e o c k x) (sl : rpow_at Q e o s l y)
    (dl : rpow_at Q e o d l z) (yx : Smaller Q e o y x) : Smaller Q e o u z := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hu := count_mul w hc hc cc
  have hv := count_mul w hs hs ss
  have ht := count_mul w hd hv dv
  have hx := abc_power_count w hc ck
  have nx := abc_power_live w hc nc ck
  have hy := abc_power_count w hs sl
  have ny := abc_power_live w hs ns sl
  have hz := abc_power_count w hd dl
  have nz := abc_power_live w hd nd dl
  obtain ⟨p,hp,xx⟩ := cd_mul w hx hx
  obtain ⟨q,hq,yy⟩ := cd_mul w hy hy
  have pq := abc_power_strict w hy ny hx nx yx nd
    (rpow_succ (rpow_one w (cd_axis w hy)) two yy) (rpow_succ (rpow_one w (cd_axis w hx)) two xx)
  obtain ⟨i,hi,up⟩ := cd_mul w hu hp
  obtain ⟨j,_,zq⟩ := cd_mul w hz hq
  obtain ⟨m,hm,zp⟩ := cd_mul w hz hp
  have ul := rpow_succ ((rpow_product w cc ck ck).mpr xx) kl up
  have tl := (rpow_product w dv dl ((rpow_product w ss sl sl).mpr yy)).mpr zq
  have ij := abc_power_mono w hu ht ut ul tl
  have jm := (abc_dilate w hq hp hz nz zq zp).mp pq
  have im := (abc_order w hm hi).resolve_left (fun mi => read_no_back w jm (within_trans w mi ij))
  exact (abc_dilate w hu hz hp (aq_live w xx nx nx)
    (aq_comm w up (cd_axis w hp)) (aq_comm w zp (cd_axis w hp))).mpr im

#print axioms AbcGapOutside
#print axioms abc_outside_iff
#print axioms abc_square_cutoff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
