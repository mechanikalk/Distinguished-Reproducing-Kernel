import AbcSliceLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d n r q x y z : X}

/-- The powers remain coprime. When their sum is cq, every prime
    image meeting the new product contains either the original
    product or q. Hence the new radical divides rq. -/
theorem abc_raised_support (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y) (xy : IntrinsicSum Q x y z)
    (hc' : rc_count Q e o q) (cq : am_mul Q e o c q z) :
    ∃ m s h, AbcPoint Q e o x y z m s ∧ am_mul Q e o r q h ∧ CountDvd Q e o s h := by
  obtain ⟨ha,hb,na,nb,cop,sum,⟨u,ab,uc⟩,rad⟩ := point
  have hc := count_add w ha hb sum
  have hu := count_mul w ha hb ab
  have hx := abc_power_count w ha ad
  have hy := abc_power_count w hb bd
  have nx := abc_power_live w ha na ad
  have ny := abc_power_live w hb nb bd
  have powers : CountCoprime Q e o x y := by
    intro g hg gx gy
    rcases hs_row_cases w g e with ge|ne
    · exact ge
    have ng : ¬ SameRow Q g o := by
      obtain ⟨_,_,mul⟩ := gx
      exact fun go => nx ((am_zero w mul).mpr (.inl go))
    obtain ⟨p,hp,pg⟩ := count_prime_factor w hg ng ne
    have pa := abc_prime_of_power w hp ha ad (cd_trans w pg gx)
    have pb := abc_prime_of_power w hp hb bd (cd_trans w pg gy)
    exact (hp.2.2.1 (cop p hp.1 pa pb)).elim
  obtain ⟨Z,m,s,_,_,_,_,_,xZ,⟨t,prod,tZ⟩,ms⟩ := abc_point_exists w hx hy nx ny powers
  have tz := am_move w tZ am_refl ((an_group w).single xZ xy) am_refl
  obtain ⟨h,hh,rq⟩ := cd_mul w rad.1 hc'
  refine ⟨m,s,h,⟨hx,hy,nx,ny,powers,xy,⟨t,prod,tz⟩,ms⟩,rq,(ms.2 h hh).mpr ?_⟩
  intro p hp np cover pm
  have prime := (count_image_prime w hp np).mpr cover
  have old : CountDvd Q e o p n → CountDvd Q e o p h :=
    (rad.2 h hh).mp ⟨q,hc',rq⟩ p hp np cover
  rcases count_euclid w prime (count_mul w hx hy prod) (count_add w hx hy xy) tz pm with pt|pz
  · have pu := abc_prime_of_power w prime hu ((rpow_product w ab ad bd).mpr prod) pt
    exact old (cd_trans w pu ⟨c,hc,uc⟩)
  rcases count_euclid w prime hc hc' cq pz with pc|pq
  · exact old (cd_trans w pc ⟨u,hu,aq_comm w uc (cd_axis w hc)⟩)
  exact cd_trans w pq ⟨r,rad.1,aq_comm w rq (cd_axis w hc')⟩

#print axioms abc_raised_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
