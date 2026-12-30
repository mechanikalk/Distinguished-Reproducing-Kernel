import BMdAlgebra3
import BMdAlgebra4
import BMdAlgebra5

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
variable {U U' Y Y' V V' W : X}

/-- Descend from p = j + 1 to j. The two comparisons at the
    higher cutoff use the same factor p + l. Only the displayed
    reciprocal-sum comparisons enter this arithmetic step. -/
theorem bmd_algebra (w : rw_marked Q e o f M D P)
    (hj : rc_count Q e o j) (jp : IntrinsicSum Q j e p)
    (hH : rc_count Q e o h) (hd : IntrinsicSum Q h e d)
    (dl : IntrinsicSum Q d d l) (lj : Within Q e o l j)
    (hc : rc_count Q e o c) (ch : IntrinsicSum Q c h p)
    (pp : am_mul Q e o p p q)
    (hU : rc_count Q e o U) (hU' : rc_count Q e o U')
    (hY' : rc_count Q e o Y')
    (hV : rc_count Q e o V) (hV' : rc_count Q e o V') (hW : rc_count Q e o W)
    (yu : Within Q e o Y U) (yy : Within Q e o Y' Y)
    (usd : ∃ r s, am_mul Q e o p U r ∧ am_mul Q e o p U' s ∧ IntrinsicSum Q s Y r)
    (ysd : ∃ r s t, am_mul Q e o p Y r ∧ am_mul Q e o p Y' s ∧
      IntrinsicSum Q s Y t ∧ Within Q e o r t)
    (vsd : ∃ r s t z, am_mul Q e o q V r ∧ am_mul Q e o q V' s ∧ am_mul Q e o c W t ∧
      IntrinsicSum Q s t z ∧ Within Q e o z r)
    (pl : IntrinsicSum Q p l b)
    (su : ∃ r s, am_mul Q e o p U' r ∧ am_mul Q e o b V' s ∧ Within Q e o r s)
    (sy : ∃ r s, am_mul Q e o p Y' r ∧ am_mul Q e o b W s ∧ Within Q e o r s)
    (jl : IntrinsicSum Q j l a) (ju : am_mul Q e o j U x) (av : am_mul Q e o a V z) :
    Within Q e o x z := by
  have hp := rc_succ hj jp
  have np := roc_live w hj jp
  have hd' := rc_succ hH hd
  have hl := count_add w hd' hd' dl
  have ha := count_add w hj hl jl
  have hb := count_add w hp hl pl
  have hq := count_mul w hp hp pp
  have nb : ¬ SameRow Q b o := by
    intro bo
    exact np (ro_proper w (roc_nonnegative w hp) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl bo).mp pl)).1
  obtain ⟨r,hr,pb⟩ := cd_mul w hp hb
  obtain ⟨m,_,jr⟩ := cd_mul w hj hr
  obtain ⟨n,_,ad⟩ := cd_mul w ha hd'
  obtain ⟨k,_,aq⟩ := cd_mul w ha hq
  obtain ⟨i,mn⟩ := (an_group w).reversible.toProbeSum.total m n
  have ik := bmd_algebra_price w hj jp hd' dl lj pp jl pl pb jr ad aq mn
  obtain ⟨g,_,qu⟩ := cd_mul w hq hU
  obtain ⟨y,_,du⟩ := cd_mul w hd' hU
  obtain ⟨t,_,rv⟩ := cd_mul w hr hV
  obtain ⟨s,ty⟩ := (an_group w).reversible.toProbeSum.total t y
  have gs := bmd_algebra_join w hp np hH hd hc ch pp hb pb hU hU' hY' hV hV' hW
    yu yy usd ysd vsd su sy qu du rv ty
  exact bmd_algebra_cancel w hj ha hr (aq_live w pb np nb) hd' hq hU hV
    jr ad aq mn ik qu du rv ty gs ju av

#print axioms bmd_algebra
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
