import HJFactors
import HJTrace

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {A B C E G H I J N U V W Y Z : X}


/-- Every actual probe walk has four scalar entries, in any sequence of frames. -/
theorem hj_axes (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (dd : am_mul Q e o d d z)
    (walk : ProbeWalk Q e o K L i d a u h v g) :
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g := by
  refine walk (fun _ u h v g => Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g)
    ⟨am_unit,am_null w,am_null w,am_unit⟩ ?_
  rintro _ U H V G _ p b x j y k ⟨ru,rh,rv,rg⟩ hp _ fr xp xo yp yo
  obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
  have one := (probe_step_iff w k' l' fr fr dd pn ru rh).mp ⟨xp,xo⟩
  have two := (probe_step_iff w k' l' fr fr dd pn rv rg).mp ⟨yp,yo⟩
  have left := norm_step_axes w ru rh one
  exact ⟨left.1,left.2,norm_step_axes w rv rg two⟩

/-- Each existing walk can be extended through the very same prime. -/
theorem hj_extend (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (walk : ProbeWalk Q e o K L i d x u h v g) (px : am_mul Q e o p x y) :
    ∃ U H V G, ProbeWalk Q e o K L i d y U H V G ∧
      NormStep Q e o z n u h U H ∧ NormStep Q e o z n v g V G := by
  obtain ⟨ru,rh,rv,rg⟩ := hj_axes w k' l' hi dd walk
  obtain ⟨b,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  have rz := am_closed w dd (ad_axis w dd)
  have rn := (norm_pair_axis w pn).1
  obtain ⟨U,H,one⟩ := norm_step_total w rz rn u h
  obtain ⟨V,G,two⟩ := norm_step_total w rz rn v g
  have first := (probe_step_iff w k' l' fr fr dd pn ru rh).mpr one
  have second := (probe_step_iff w k' l' fr fr dd pn rv rg).mpr two
  exact ⟨U,H,V,G,probe_walk_step walk hp px fr first second,one,two⟩

/-- Every walk to an associate at the next exponent actually arises
    over an associate at the previous one, with the fixed norm n. -/
theorem hj_strip (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (dd : am_mul Q e o d d z)
    (pow : rpow_at Q e o p a x) (inc : IntrinsicSum Q a e c) (px : am_mul Q e o p x y)
    (ym : Associate Q e o i y m) (walk : ProbeWalk Q e o K L i d m U H V G) :
    ∃ b u h v g, Associate Q e o i x b ∧ ProbeWalk Q e o K L i d b u h v g ∧
      NormStep Q e o z n u h U H ∧ NormStep Q e o z n v g V G := by
  rcases (hj_peel w hi walk).2 with ⟨rfl,_⟩|⟨q,b,r,u,h,v,g,hq,prev,hr,rq,fr,xp,xo,yp,yo⟩
  · have unit := (associate_unit w).mp (associate_back w ym)
    exact (prime_misses_unit w hi hp unit ⟨x,(hj_factors w hi hp pow).1,px⟩).elim
  have pair := hj_predecessor w hi hp pow inc px ym hr hq rq
  have rn := hj_same_norm w hi pn hr.1 pair.1
  obtain ⟨ru,rh,rv,rg⟩ := hj_axes w k' l' hi dd prev
  exact ⟨q,u,h,v,g,pair.2,prev,
    (probe_step_iff w k' l' fr fr dd rn ru rh).mp ⟨xp,xo⟩,
    (probe_step_iff w k' l' fr fr dd rn rv rg).mp ⟨yp,yo⟩⟩

#print axioms hj_axes
#print axioms hj_extend
#print axioms hj_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
