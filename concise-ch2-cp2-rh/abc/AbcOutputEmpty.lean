import AbcOutputHeight
import AbcOutputSlice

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

/-- For every sufficiently large output z the slice admits a bound W
    whose successor raised to the successor index is at most z. -/
def AbcOutputRoot (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ z, rc_count Q e o z → Smaller Q e o Z z →
        ∃ W U x, rc_count Q e o W ∧ IntrinsicSum Q W e U ∧ rpow_at Q e o U l x ∧
          Within Q e o x z ∧ AbcAtMost Q e o W (AbcOutputSlice Q e o k l z)

/-- Every positive label gives r^l ≤ (jr)^l < c^k. Above the
    output threshold even a listing with a first entry is impossible. -/
theorem abc_output_empty (w : rw_marked Q e o f M D P)
    (bound : AbcOutputTail Q e o) : AbcOutputRoot Q e o := by
  intro k l hk nk kl
  obtain ⟨Z,hZ,nZ,limit⟩ := bound k hk nk
  have hl := rc_succ hk kl
  have el : rpow_at Q e o e l e :=
    hl (fun i => rpow_at Q e o e i e)
      (fun _ io => rpow_null am_unit io am_refl)
      (fun _ _ prev step => rpow_succ prev step am_one_left)
  refine ⟨Z,hZ,nZ,?_⟩
  intro z hz Zz
  have nz : ¬ SameRow Q z o := fun zo =>
    read_no_back w Zz ⟨Z,hZ,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩
  obtain ⟨g,hg,ge⟩ := (rc_cases hz).resolve_left nz
  refine ⟨o,e,e,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1,
    el,⟨g,hg,an_swap w ge⟩,?_⟩
  intro N T hN total _
  refine (abc_order w hN (rc_null am_refl)).resolve_right ?_
  intro oN
  obtain ⟨a,b,j,_,hj,nj,c,n,r,t,u,v,point,cz,jr,tl,ck,uv⟩ :=
    total o (rc_null am_refl) oN
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have rt := divisor_within w hr (aq_live w jr nj nr)
    ⟨j,hj,aq_comm w jr (cd_axis w hr)⟩
  obtain ⟨y,rl,hy,_⟩ := abc_power w hr nr hl
  have yu := abc_power_mono w hr (count_mul w hj hr jr) rt rl tl
  have yv := (abc_order w (abc_power_count w hc ck) hy).resolve_left
    (fun vy => read_no_back w uv (within_trans w vy yu))
  exact read_no_back w Zz (limit a b c n r z l y v point cz kl rl ck yv)

#print axioms AbcOutputRoot
#print axioms abc_output_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
