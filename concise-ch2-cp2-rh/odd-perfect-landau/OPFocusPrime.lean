import OPFocusPrimePower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Every proper divisor of k+1 has predecessor at most j, hence
    fits within J. Two proper factors would put k+1 below or at J².
    The same bound J² ≤ k therefore forces prime length. -/
theorem op_focus_prime {L J U : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hJ : rc_count Q e o J) (small : Smaller Q e o j J) (jj : am_mul Q e o J J U)
    (uk : Within Q e o U k) (ke : IntrinsicSum Q k e L) : CountPrime Q e o L := by
  have hk := rpow_count pow
  have nL := roc_live w hk ke
  have one := count_one w
  have nJ : ¬ SameRow Q J o := fun jo =>
    read_no_back w small ⟨j,hj,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  have nk : ¬ SameRow Q k o := by
    intro ko
    obtain ⟨g,hg,ug⟩ := uk
    exact aq_live w jj nJ nJ (ro_proper w (roc_nonnegative w (count_mul w hJ hJ jj))
      (roc_nonnegative w hg) ((ag_rows w am_refl am_refl ko).mp ug)).1
  have ne : ¬ SameRow Q L e := fun eq => nk (rc_injective w ke
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨d,hd,de⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have nd : ¬ SameRow Q d o := fun do' =>
    hr.2.2.1 (am_rev ((rc_add_zero w do').mp (an_swap w de)))
  have er : Smaller Q e o e r := ⟨d,hd,nd,an_swap w de⟩
  have side : ∀ x y, rc_count Q e o x → rc_count Q e o y → am_mul Q e o x y L →
      (¬ SameRow Q y e) → Within Q e o x J := by
    intro x y hx hy xy ny
    have nx : ¬ SameRow Q x o := fun xo => nL ((am_zero w xy).mpr (.inl xo))
    obtain ⟨l,hl,le⟩ := (rc_cases hx).resolve_left nx
    obtain ⟨c,_,short,_⟩ := rpow_total w (cd_axis w hr.1) hl
    have cj := op_focus_prime_power w hr pow power hp hj pj ke hx hy xy ny le short
    exact op_many_succ w (op_limit_strict w hl hJ
      (within_trans w (op_pow_covers w hr.1 er short) cj) small) le
  refine ⟨rc_succ hk ke,nL,ne,?_⟩
  intro x y hx hy xy
  rcases hs_row_cases w x e with xe|nx
  · exact .inl xe
  rcases hs_row_cases w y e with ye|ny
  · exact .inr ye
  have xj := side x y hx hy xy ny
  have yj := side y x hy hx (aq_comm w xy (cd_axis w hy)) nx
  exact (read_no_back w ⟨e,one,am_one_live w,ke⟩
    (within_trans w (op_mul_limits w hJ hy xj yj xy jj) uk)).elim

#print axioms op_focus_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
