import OPNestPrime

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

/-- Equal prime rows above their respective even inputs have
    equal cofactors. The even root fixes the common input first. -/
theorem op_nest_threshold_unique {p' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hp : CountPrime Q e o p) (eq : SameRow Q p p')
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x) (xp : Smaller Q e o x p)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (hy : rc_count Q e o y) (dy : CountDvd Q e o d y) (yp : Smaller Q e o y p')
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e m)
    (hr : rc_count Q e o r) (pr : am_mul Q e o p' r m) : SameRow Q q r := by
  have hd := rc_succ (count_one w) two
  have pn : CountDvd Q e o p n := ⟨q,hq,pq⟩
  have odd : ¬ CountDvd Q e o d p := fun dp =>
    am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
      ((op_column_omit w hx dx xx ae).1 d hd (cd_self w hd) (cd_trans w dp pn)))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,only⟩ := op_single_root w two hp odd ⟨x,a,n,hx,xx,ae,pn⟩
  obtain ⟨i,hi,ni,yi⟩ := yp
  have yp' : Smaller Q e o y p := ⟨i,hi,ni,(ag_rows w am_refl am_refl (am_rev eq)).mp yi⟩
  have mul := am_move w pr (am_rev eq) am_refl am_refl
  have xy := am_trans (only x a n hx dx xp xx ae pn)
    (am_rev (only y c m hy dy yp' yy ce ⟨r,hr,mul⟩))
  have ac := am_congr w xx yy xy xy
  exact (am_cancel w hp.2.1 pq mul).mpr
    ((an_group w).single ((ag_rows w ac am_refl am_refl).mp ae) ce)

/-- A finite product decides whether a row has already occurred,
    even when its predicate has several representatives per row. -/
theorem op_nest_threshold_seen {B : X → Prop} (w : rw_marked Q e o f M D P)
    (prod : OPRowProduct Q e o B k u) (q : X) :
    (∃ b, B b ∧ SameRow Q b q) ∨ ∀ b, B b → ¬ SameRow Q b q := by
  refine prod (fun U _ _ => (∃ b, U b ∧ SameRow Q b q) ∨ ∀ b, U b → ¬ SameRow Q b q) ?_ ?_
  · exact fun _ _ _ empty _ _ => .inr fun b hit => (empty b hit).elim
  intro U V a _ _ _ _ hit _ drop ih _ _
  rcases hs_row_cases w a q with aq|miss
  · exact .inl ⟨a,hit,aq⟩
  rcases ih with ⟨b,vb,bq⟩|fresh
  · exact .inl ⟨b,((drop b).mp vb).1,bq⟩
  exact .inr fun b ub bq =>
    fresh b ((drop b).mpr ⟨ub,fun ba => miss (am_trans (am_rev ba) bq)⟩) bq

#print axioms op_nest_threshold_unique
#print axioms op_nest_threshold_seen
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
