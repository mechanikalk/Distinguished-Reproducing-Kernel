import AbcMassLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X}

/-- Choose the two powers defining high labels separately for each
    exponent. The choice must apply to every sufficiently large cutoff. -/
def AbcVaryingCut (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ h v, rc_count Q e o h ∧ rc_count Q e o v ∧ Smaller Q e o v h ∧
      ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
        ∀ Y, rc_count Q e o Y → Smaller Q e o z Y →
          ∃ W, rc_count Q e o W ∧ Smaller Q e o W Y ∧ AbcAtMost Q e o W (AbcHigh Q e o h v k Y)

/-- For the height test at k only the pair chosen at 2(k+1) is used.
    Its threshold bounds the height of every exception at k. -/
theorem abc_varying_tail (w : rw_marked Q e o f M D P)
    (all : AbcVaryingCut Q e o) : AbcTail Q e o := by
  intro k hk _
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨L,ll⟩ := plus l l
  have hl := rc_succ hk kl
  have nL : ¬ SameRow Q L o := fun Lo => roc_live w hk kl
    (ro_proper w (roc_nonnegative w hl) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl Lo).mp ll)).1
  obtain ⟨h,v,hh,hv,vh,z,hz,nz,limit⟩ := all L (count_add w hl hl ll) nL
  refine ⟨z,hz,nz,?_⟩
  intro a b c n r i x y point ki ck ri yx
  have hc := (abc_positive w point).1
  refine (abc_order w hc hz).resolve_right ?_
  intro zc
  obtain ⟨W,_,Wc,cap⟩ := limit c hc zc
  have rl := rpow_move w ri am_refl ((an_group w).single ki kl) am_refl
  exact read_no_back w Wc (abc_high_lift w hh hv vh point kl ll ck rl yx cap)

#print axioms AbcVaryingCut
#print axioms abc_varying_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
