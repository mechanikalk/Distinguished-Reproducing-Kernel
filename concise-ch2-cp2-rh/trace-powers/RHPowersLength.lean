import RHPowersContract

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

theorem powers_root (w : rw_marked Q e o f M D P) (pn : ro_positive Q e o n) :
    ∃ b, ro_positive Q e o b ∧ am_mul Q e o b b n := by
  obtain ⟨t,st,tt⟩ := pn.1
  rcases ro_trichotomy w st with z|p|⟨b,p,tb⟩
  · exact False.elim (pn.2 ((am_zero w tt).mpr (.inl z)))
  · exact ⟨t,p,tt⟩
  have rt := ad_axis w tt
  have neg : hs_sign Q o false t b := tb
  exact ⟨b,p,signed_product_cancel w rt rt tt neg neg⟩

theorem powers_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) :
    (¬ SameRow Q n e) ∧ ∃ b, ro_positive Q e o b ∧ am_mul Q e o b b n := by
  refine ⟨?_,powers_root w (endpoint_positive w hp.2.1 pn)⟩
  intro ne
  obtain ⟨j,sj,pj⟩ := pn
  exact hp.2.2.1 ((associate_unit w).mpr ((unit_iff_norm w hi hp.1).mpr
    ⟨j,sj,am_move w pj am_refl am_refl ne⟩))

/-- The distance from b=√n to any unit phase is positive. -/
theorem powers_length (w : rw_marked Q e o f M D P)
    (ne : ¬ SameRow Q n e) (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (nu : NormAt Q e o u e) :
    ∃ x m A, IntrinsicSum Q u x b ∧ NormAt Q e o x m ∧ ro_positive Q e o A ∧ am_mul Q e o A A m := by
  obtain ⟨_,su,_⟩ := id nu
  obtain ⟨x,ux⟩ := (an_group w).reversible.onto u b
  obtain ⟨m,xm⟩ := scalar_norm w (az_diff_axis w (am_star_axis w su) (ad_axis w bb) ux)
  have nx : ¬ SameRow Q x o := by
    intro xo
    have ub := (rc_add_zero w xo).mp ux
    obtain ⟨t,ut,mt⟩ := nu
    have bt := am_star_congr w (ro_self w pb.1) ut (am_rev ub)
    exact ne (am_congr w bb mt (am_rev ub) bt)
  obtain ⟨A,pa,aa⟩ := powers_root w (endpoint_positive w nx xm)
  exact ⟨x,m,A,ux,xm,pa,aa⟩

/-- The sum of b u and b u* is n+1−N(b−u). -/
theorem powers_center (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (bb : am_mul Q e o b b n)
    (uv : am_star Q e o u v) (unit : am_mul Q e o u v e)
    (ux : IntrinsicSum Q u x b) (xm : NormAt Q e o x m)
    (bu : am_mul Q e o b u α) (bv : am_mul Q e o b v β)
    (sum : IntrinsicSum Q α β t) (ne : IntrinsicSum Q n e k) :
    IntrinsicSum Q t m k := by
  have sb := ro_self w pb.1
  have ub := hs_pair_product w sb (aq_comm w bu (am_star_axis w uv))
  have vu := hs_pair_product w (am_star_rev w uv) bv
  exact plane_gap w (hs_pair_product w sb bb) (hs_pair_product w (am_star_rev w uv) unit)
    ux (norm_pair_axis w xm) vu ub ne (an_swap w sum)

#print axioms powers_root
#print axioms powers_norm
#print axioms powers_length
#print axioms powers_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
