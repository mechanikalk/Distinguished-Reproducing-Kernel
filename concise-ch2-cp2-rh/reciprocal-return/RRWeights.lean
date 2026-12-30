import RRInitial
import RRProbeRatio
import RRSplitLaws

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

variable {W : X → X → X → Prop}

/-- Build the moment graph directly from the gap coefficient and
    the two successor factors. This contains no table weight definition. -/
def RRWeight (Q : X → X → Prop) (e o n k j t : X) : Prop :=
  ∃ u b h, am_mul Q e o n u e ∧ IntrinsicSum Q u b e ∧
    RRInitial Q e o n h ∧ RRSplitPower Q e o u b h k j t

/-- At a reciprocal, the relative factor is precisely the predecessor.
    In particular the exceptional zero factor at the unit is included. -/
theorem rr_predecessor (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (ub : IntrinsicSum Q u b e) :
    RRMultiplier Q e o u b p ↔ IntrinsicSum Q p e n := by
  have pu := cut_inverse w pn nu
  have ru := am_star_axis w (ro_self w pu.1)
  have rb := az_diff_axis w ru am_unit ub
  have rn := ad_axis w nu
  have step : ∀ x, IntrinsicSum Q x e n → am_mul Q e o x u b := by
    intro x xn
    obtain ⟨y,xy,_⟩ := am_total w (az_diff_axis w am_unit rn (an_swap w xn)) u
    have uy := ad_right w (an_group w) (an_swap w xn) am_one_left xy nu
    exact am_move w xy am_refl am_refl ((an_group w).cancel uy ub am_refl)
  refine (rr_multiplier w ru rb).trans ⟨?_,step p⟩
  intro pb
  obtain ⟨x,ex⟩ := (an_group w).reversible.onto e n
  have xp := (am_cancel w pu.2 (aq_comm w (step x (an_swap w ex)) ru)
    (aq_comm w pb ru)).mpr am_refl
  exact (ag_rows w xp am_refl am_refl).mp (an_swap w ex)

/-- This relative factor acts on the actual two children, even if the
    parent is zero. No division by a moment observation is used. -/
theorem rr_children (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (ub : IntrinsicSum Q u b e) (prev : IntrinsicSum Q p e n)
    (split : RRSplit Q e o u b h W) (ck : rc_count Q e o k) (cj : rc_count Q e o j)
    (ki : IntrinsicSum Q k e i) (jm : IntrinsicSum Q j e m)
    (wt : W k j t) (wx : W i j x) (wy : W k m y) :
    IntrinsicSum Q x y t ∧ am_mul Q e o p x y := by
  have ru := am_star_axis w (ro_self w (cut_inverse w pn nu).1)
  have pb := (rr_multiplier w ru (az_diff_axis w ru am_unit ub)).mp
    ((rr_predecessor w pn nu ub).mpr prev)
  obtain ⟨first,second⟩ := split.2 k j t ck cj wt
  have ux := (first i x ki).mp wx
  have by' := (second m y jm).mp wy
  exact ⟨ad_right w (an_group w) ub ux by' am_one_left,rr_factor w pb ux by'⟩

/-- This construction precedes comparison with any existing weights.
    It works for all representatives of the three intermediate rows. -/
theorem rr_power_graph (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (ub : IntrinsicSum Q u b e) (init : RRInitial Q e o n h) :
    RRWeight Q e o n k j t ↔ RRSplitPower Q e o u b h k j t := by
  constructor
  · rintro ⟨x,y,z,nx,xy,start,a,d,g,xk,yj,ad,gz⟩
    have xu := (am_cancel w pn.2 nx nu).mpr am_refl
    have yb := (an_group w).cancel ((ag_rows w xu am_refl am_refl).mp xy) ub am_refl
    have zh := am_congr w ((rr_initial w pn nu).mp start)
      ((rr_initial w pn nu).mp init) am_refl am_refl
    exact ⟨a,d,g,rpow_base w xk xu,rpow_base w yj yb,ad,am_move w gz am_refl zh am_refl⟩
  · exact fun power => ⟨u,b,h,nu,ub,init,power⟩

theorem rr_native_split (w : rw_marked Q e o f M D P)
    (pn : ro_positive Q e o n) (nu : am_mul Q e o n u e)
    (ub : IntrinsicSum Q u b e) (init : RRInitial Q e o n h) :
    RRSplit Q e o u b h (RRWeight Q e o n) := by
  have ru := am_star_axis w (ro_self w (cut_inverse w pn nu).1)
  exact (rr_split_iff w ru (az_diff_axis w ru am_unit ub)).mpr
    (fun _ _ _ _ _ => rr_power_graph w pn nu ub init)

/-- The graph of a split family is exactly the arithmetic graph iff
    its base reproduces the mixed return against every column. -/
theorem rr_exact (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pn : ro_positive Q e o n) (nm : IntrinsicSum Q n e m)
    (nu : am_mul Q e o n u e) (mv : am_mul Q e o m v e)
    (ub : IntrinsicSum Q u b e) (split : RRSplit Q e o u b h W) :
    RRThrough Q e o K L u v h ↔ ∀ k j t, rc_count Q e o k → rc_count Q e o j →
      (W k j t ↔ RRWeight Q e o n k j t) := by
  have pu := cut_inverse w pn nu
  have pv := cut_inverse w (ro_rise w pn.1 (ro_unit w) nm) mv
  have ru := am_star_axis w (ro_self w pu.1)
  obtain ⟨l,uu,unique⟩ := am_total w ru u
  have native := rr_native_split w pn nu ub ((rr_initial w pn nu).mpr uu)
  have same : am_mul Q e o u u h ↔ SameRow Q h l :=
    ⟨unique h,fun hl => am_move w uu am_refl am_refl (am_rev hl)⟩
  exact ((rr_through_iff w kc lc (ro_self w pu.1) (am_star_axis w (ro_self w pv.1))
    pv.2).trans same).trans (rr_split_equal w ru (az_diff_axis w ru am_unit ub) split native).symm

/-- The two graphs coincide in both directions for every output name.
    This is the comparison with the older compact-diagonal construction. -/
theorem rr_weight_read (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (pn : ro_positive Q e o n) (rd : K n n c) :
    RRWeight Q e o n k j t ↔ CutWeight Q e o K k j c t := by
  constructor
  · rintro ⟨u,b,h,nu,ub,init,power⟩
    exact (rr_cut_power w kc pn rd nu ub ((rr_initial w pn nu).mp init)).mpr power
  · intro term
    obtain ⟨u,ru,_,_,nu,_⟩ := am_inverse w (am_star_axis w (ro_self w pn.1)) pn.2
    obtain ⟨b,ub⟩ := (an_group w).reversible.onto u e
    obtain ⟨h,uu,_⟩ := am_total w ru u
    exact ⟨u,b,h,nu,ub,(rr_initial w pn nu).mpr uu,(rr_cut_power w kc pn rd nu ub uu).mp term⟩

#print axioms RRWeight
#print axioms rr_predecessor
#print axioms rr_children
#print axioms rr_power_graph
#print axioms rr_native_split
#print axioms rr_exact
#print axioms rr_weight_read

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
