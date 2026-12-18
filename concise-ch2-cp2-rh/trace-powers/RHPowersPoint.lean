import RHPowersChart

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

variable {ι : X}

/-- At d=ι A the square is −A² and the adjoint is −d. -/
theorem powers_imaginary (w : rw_marked Q e o f M D P)
    (turn : Turn Q e o ι) (pa : ro_positive Q e o A) (aa : am_mul Q e o A A m)
    (ia : am_mul Q e o ι A d) :
    (∃ z, am_mul Q e o d d z ∧ IntrinsicSum Q m z o) ∧
    ∃ j, am_star Q e o d j ∧ IntrinsicSum Q d j o := by
  obtain ⟨b,rb,ib,_⟩ := am_star_total w (ad_axis w ia)
  obtain ⟨inv,_⟩ := turn_star w turn ib
  obtain ⟨p,ep,ii⟩ := turn
  obtain ⟨z,mz,_⟩ := (an_group w).inverse m
  obtain ⟨j,bj,_⟩ := am_total w rb A
  exact ⟨⟨z,aq_quad w ii aa ia ia ((an_left w ep).mpr mz),mz⟩,
    j,ac_star_product w ib (ro_self w pa.1) ia bj,ad_right w (an_group w) inv ia bj am_zero_left⟩

theorem powers_on_line (w : rw_marked Q e o f M D P)
    (ne : ¬ SameRow Q n e) (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (band : PrimeBand Q e o n s) : Critical Q e o s := by
  have rs : Aligned Q e s := by
    obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,pr,_⟩,_⟩ := band
    exact ad_axis w pr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pa,aa,turn,ia,sa,ad⟩ := powers_chart w ne pb bb band
  obtain ⟨_,j,dj,sj⟩ := powers_imaginary w turn pa aa ia
  exact (residual_line w rs sa ad dj sj).mp am_refl

/-- Realize a prescribed turn and positive length at an actual
    parameter, by solving 2s=1+d on the recovered axis. -/
theorem powers_point (w : rw_marked Q e o f M D P)
    (turn : Turn Q e o ι) (pa : ro_positive Q e o A) (aa : am_mul Q e o A A m) :
    ∃ s a d c z, Aligned Q e s ∧ am_mul Q e o ι A d ∧ IntrinsicSum Q s a e ∧
      IntrinsicSum Q a d s ∧ Casimir Q e o s c ∧ IntrinsicSum Q c e z ∧
      IntrinsicSum Q m z o ∧ Critical Q e o s := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  obtain ⟨d,ia,_⟩ := am_total w (turn_axis w turn) A
  obtain ⟨⟨z,dd,mz⟩,j,dj,sj⟩ := powers_imaginary w turn pa aa ia
  obtain ⟨u,ru,ed,_⟩ := ah_sum w am_unit (ad_axis w dd)
  obtain ⟨_,ee⟩ := total e e
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) ee
  obtain ⟨s,ts⟩ := solve_scale w pt u
  have rs := divide_axis w pt ts ru
  obtain ⟨a,sa⟩ := group.reversible.onto s e
  have ad := an_swap w (az_difference w ed ((ri_double w ee).mp ts) sa)
  obtain ⟨q,sq,_⟩ := am_total w rs a
  obtain ⟨i',neg,_⟩ := group.inverse q
  obtain ⟨v,twice⟩ := total i' i'
  obtain ⟨c,four⟩ := total v v
  obtain ⟨_,shift⟩ := total c e
  have same := am_congr w (shift_square w sa sq neg twice four shift ad) dd am_refl am_refl
  exact ⟨s,a,d,c,z,rs,ia,sa,ad,⟨a,q,i',v,sa,sq,neg,twice,four⟩,
    (ag_rows w am_refl am_refl same).mp shift,mz,(residual_line w rs sa ad dj sj).mp am_refl⟩

/-- Realize the split on both sides of a phase approximation. -/
theorem powers_band (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (nu : NormAt Q e o u e) (ux : IntrinsicSum Q u x b) (xm : NormAt Q e o x m)
    (mz : IntrinsicSum Q m z o) :
    ∃ j t v α β, IntrinsicSum Q n z j ∧ IntrinsicSum Q j e t ∧
      am_star Q e o u v ∧ am_mul Q e o b u α ∧ am_mul Q e o b v β ∧
      am_star Q e o α β ∧ am_mul Q e o α β n ∧ IntrinsicSum Q α β t := by
  have group := an_group w
  have total := group.reversible.toProbeSum.total
  have rb := ad_axis w bb
  obtain ⟨v,uv,unit⟩ := nu
  obtain ⟨α,bu,_⟩ := am_total w rb u
  obtain ⟨β,bv,_⟩ := am_total w rb v
  obtain ⟨t,ab⟩ := total α β
  obtain ⟨k,nk⟩ := total n e
  obtain ⟨j,nz⟩ := total n z
  have tm := powers_center w pb bb uv unit ux xm bu bv ab nk
  have kz := ro_back w tm mz
  have je := defect_assoc w (an_swap w nz) nk (an_swap w kz)
  exact ⟨j,t,v,α,β,nz,je,uv,bu,bv,ac_star_product w (ro_self w pb.1) uv bu bv,
    aq_quad w bb unit bu bv (am_one_right w (am_closed w bb rb)),ab⟩

#print axioms powers_imaginary
#print axioms powers_on_line
#print axioms powers_point
#print axioms powers_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
