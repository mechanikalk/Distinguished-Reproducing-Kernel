import RRNeighbor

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

/-- A candidate coefficient for a positive input, specified with only
    the successor, inverses, and a cross multiplication of the gap. -/
def RRInitial (Q : X → X → Prop) (e o n h : X) : Prop :=
  ∃ m u v, IntrinsicSum Q n e m ∧ am_mul Q e o n u e ∧
    am_mul Q e o m v e ∧ RRGap Q e o u v h

/-- Regardless of the representatives of either reciprocal, the
    arithmetic test is equivalent to the square at the original row. -/
theorem rr_gap_square (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nm : IntrinsicSum Q n e m)
    (nu : am_mul Q e o n u e) (mv : am_mul Q e o m v e) :
    RRGap Q e o u v h ↔ am_mul Q e o u u h := by
  have pu := cut_inverse w pn nu
  have pv := cut_inverse w (ro_rise w pn.1 (ro_unit w) nm) mv
  have ru := am_star_axis w (ro_self w pu.1)
  have rv := am_star_axis w (ro_self w pv.1)
  obtain ⟨g,uv,_⟩ := am_total w ru v
  have gap := (rr_neighbor w nm nu mv ru rv uv).1
  have eq := rr_cross (c := h) w ru rv pv.2 uv
  constructor
  · rintro ⟨d,z,vd,hv,du⟩
    exact eq.mp ⟨z,hv,am_move w du ((an_group w).cancel vd gap am_refl) am_refl am_refl⟩
  · intro uu
    obtain ⟨z,hv,gu⟩ := eq.mpr uu
    exact ⟨g,z,gap,hv,gu⟩

theorem rr_initial (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e) :
    RRInitial Q e o n h ↔ am_mul Q e o u u h := by
  constructor
  · rintro ⟨m,x,v,nm,nx,mv,gap⟩
    have xu := (am_cancel w pn.2 nx nu).mpr am_refl
    exact am_move w ((rr_gap_square w pn nm nx mv).mp gap) xu xu am_refl
  · intro uu
    obtain ⟨m,rm,nm,_⟩ := ah_sum w (ad_axis w nu) am_unit
    obtain ⟨v,_,_,_,mv,_⟩ := am_inverse w rm (ro_rise w pn.1 (ro_unit w) nm).2
    exact ⟨m,u,v,nm,nu,mv,(rr_gap_square w pn nm nu mv).mpr uu⟩

theorem rr_initial_one (w : rw_marked Q e o f M D P) :
    RRInitial Q e o e h ↔ SameRow Q h e := by
  refine (rr_initial w (ro_unit w) am_one_left).trans ?_
  exact ⟨fun ee => am_congr w ee am_one_left am_refl am_refl,
    fun he => am_move w am_one_left am_refl am_refl (am_rev he)⟩

/-- The two movements of the same pair are visible separately. The
    initial and next readings both have the arithmetic gap description. -/
def RRStep (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (n m u v : X) : Prop :=
  ∃ a g h l, am_mul Q e o n v a ∧ IntrinsicSum Q v a e ∧
    am_mul Q e o a u v ∧ IntrinsicSum Q v g u ∧ am_mul Q e o u v g ∧
    hs_decode Q e K L v u g ∧ hs_decode Q e K L u v g ∧
    RRRecovery Q e o K L u v h ∧ RRInitial Q e o n h ∧ RRInitial Q e o m l ∧
    hs_decode Q e K L u u h ∧ hs_decode Q e K L v v l ∧
    am_mul Q e o a h g ∧ am_mul Q e o a g l ∧
    ∃ d, am_mul Q e o a a d ∧ am_mul Q e o d h l

theorem rr_step (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pn : ro_positive Q e o n) (nm : IntrinsicSum Q n e m)
    (nu : am_mul Q e o n u e) (mv : am_mul Q e o m v e) :
    RRStep Q e o K L n m u v := by
  have pm := ro_rise w pn.1 (ro_unit w) nm
  have su := ro_self w (cut_inverse w pn nu).1
  have pv := cut_inverse w pm mv
  have sv := ro_self w pv.1
  have ru := am_star_axis w su
  have rv := am_star_axis w sv
  obtain ⟨g,uv,_⟩ := am_total w ru v
  obtain ⟨gap,a,na,av,au⟩ := rr_neighbor w nm nu mv ru rv uv
  obtain ⟨h,uu,_⟩ := am_total w ru u
  obtain ⟨l,vv,_⟩ := am_total w rv v
  exact ⟨a,g,h,l,na,an_swap w av,au,gap,uv,
    (hs_decode_pair w kc lc am_refl).mp (hs_pair_product w su (aq_comm w uv rv)),
    (hs_decode_pair w kc lc am_refl).mp (hs_pair_product w sv uv),
    rr_recovery w kc lc su rv pv.2 uv gap uu,(rr_initial w pn nu).mpr uu,
    (rr_initial w pm mv).mpr vv,(rr_diagonal w kc lc su).mpr uu,
    (rr_diagonal w kc lc sv).mpr vv,rr_advance w au uu uv vv⟩

#print axioms RRInitial
#print axioms rr_gap_square
#print axioms rr_initial
#print axioms rr_initial_one
#print axioms RRStep
#print axioms rr_step

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
