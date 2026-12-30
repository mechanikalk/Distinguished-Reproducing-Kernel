import AbcWindowTest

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

variable {H : X}

/-- Even an isolated return at a positive exponent forces all
    simultaneous readings at every endpoint covering the sum. -/
theorem abc_window_early (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (sum : IntrinsicSum Q a b c)
    (hs : rc_count Q e o s) (nj : ¬ SameRow Q j o) (pass : AbcWindowHit Q e o j a b c s)
    (clock : AbcWindow Q e o H t) (cH : Within Q e o c H) :
    AbcWindowHit Q e o t a b c s := by
  obtain ⟨x,u,sx,au,xa,xb,xc,ub⟩ := pass
  have hc := count_add w ha hb sum
  have nc := abc_add_live w ha hb na sum
  have lift {i : X} (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
      (xi : CongruentCount Q e o i x o) : AbcSmooth Q e o s i :=
    ⟨hi,ni,fun _ hp pi => abc_prime_of_power w hp hs sx
      (cd_trans w pi (residue_zero_dvd w hi xi))⟩
  have cop : CountCoprime Q e o b a := by
    obtain ⟨v,hv,ve⟩ := (rc_cases (abc_power_count w ha au)).resolve_left (abc_power_live w ha na au)
    have bv := residue_gap_dvd w hb hv (an_swap w ve) (residue_symm ub)
    intro i hi ib ia
    have iu := cd_trans w ia (abc_fold_divides w ha nj au)
    obtain ⟨_,hk,ik⟩ := cd_diff w hi (count_one w) (cd_trans w ib bv) iu ve
    exact (factor_one w hi hk ik).1
  have aH := within_trans w (show Within Q e o a c from ⟨b,hb,sum⟩) cH
  have bH := within_trans w (show Within Q e o b c from ⟨a,ha,an_swap w sum⟩) cH
  obtain ⟨X',_,sX,_⟩ := rpow_total w (cd_axis w hs) clock.1
  obtain ⟨U,_,aU,_⟩ := rpow_total w (cd_axis w ha) clock.1
  exact ⟨X',U,sX,aU,(abc_window_smooth w clock ha na aH hs sX).mpr (lift ha na xa),
    (abc_window_smooth w clock hb nb bH hs sX).mpr (lift hb nb xb),
    (abc_window_smooth w clock hc nc cH hs sX).mpr (lift hc nc xc),
    clock.2.2.2 b a U hb nb bH ha cop aU⟩

/-- The open exclusion can be phrased using only the four residues,
    positive counts, addition, order and powers. There is no demand
    that the tested exponent be a simultaneous period. -/
def AbcWindowExclusion (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧
      ∀ a b c s l x y j,
        rc_count Q e o a → rc_count Q e o b → (¬ SameRow Q a o) → (¬ SameRow Q b o) →
        IntrinsicSum Q a b c → Smaller Q e o h c →
        rc_count Q e o s → (¬ SameRow Q s o) → IntrinsicSum Q k e l →
        rpow_at Q e o c k x → rpow_at Q e o s l y → Smaller Q e o y x →
        (¬ SameRow Q j o) → ¬ AbcWindowHit Q e o j a b c s

theorem abc_window_exclusion (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcWindowExclusion Q e o := by
  refine (abc_window_iff w).trans ⟨?_,?_⟩
  · intro test k hk nk
    obtain ⟨h,hh,nh,exclude⟩ := test k hk nk
    refine ⟨h,hh,nh,?_⟩
    intro a b c s l x y j ha hb na nb sum high hs ns kl ck sl yx nj pass
    obtain ⟨t,clock⟩ := abc_window_clock w (count_add w ha hb sum)
    have cc := abc_within_self w c
    exact exclude c t a b c s l x y clock ha hb na nb sum cc high hs ns kl ck sl yx
      (abc_window_early w ha hb na nb sum hs nj pass clock cc)
  intro test k hk nk
  obtain ⟨h,hh,nh,exclude⟩ := test k hk nk
  refine ⟨h,hh,nh,?_⟩
  intro H t a b c s l x y clock ha hb na nb sum _ high hs ns kl ck sl yx
  exact exclude a b c s l x y t ha hb na nb sum high hs ns kl ck sl yx clock.2.1

#print axioms abc_window_early
#print axioms AbcWindowExclusion
#print axioms abc_window_exclusion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
