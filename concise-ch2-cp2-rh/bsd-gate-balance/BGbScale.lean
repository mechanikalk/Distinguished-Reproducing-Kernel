import BGbPower
import BGbBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

theorem bgb_ceiling (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (ij : IntrinsicSum Q i e j) (pv : rpow_at Q e o p j v) (dy : rpow_at Q e o d i y)
    (grid : BUCount Q e o A B p N) (Ny : am_mul Q e o N y u) :
    ∃ r, IntrinsicSum Q v v r ∧ ∃ s, IntrinsicSum Q r v s ∧ Within Q e o u s := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,two⟩ := plus e e
  obtain ⟨b,three⟩ := plus a e
  have ha := rc_succ (count_one w) two
  have hb := rc_succ ha three
  obtain ⟨q,_,bp⟩ := cd_mul w hb hp.1
  have hv := bmo_count w hp.1 pv
  obtain ⟨r,_,av⟩ := cd_mul w ha hv
  obtain ⟨s,_,bv⟩ := cd_mul w hb hv
  exact ⟨r,ad_right w (an_group w) two am_one_left am_one_left av,
    s,ad_right w (an_group w) three av am_one_left bv,
    bgb_power w hp hd de ij pv dy Ny hb bv bp (bb_grid w hA hB hp grid two three bp)⟩

/-- The numerator, power and denominator are positive counts. -/
theorem bgb_live (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e p)
    (pv : rpow_at Q e o p j v) (dy : rpow_at Q e o d i y)
    (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o) (Ny : am_mul Q e o N y u) :
    rc_count Q e o v ∧ ¬ SameRow Q v o ∧ rc_count Q e o y ∧ ¬ SameRow Q y o ∧
      rc_count Q e o u ∧ ¬ SameRow Q u o := by
  have nd := fun eq => hp.2.2.1 (am_rev ((rc_add_zero w eq).mp (an_swap w de)))
  have hy := bmo_count w hd dy
  have ny := bmo_live w nd dy
  exact ⟨bmo_count w hp.1 pv,bmo_live w hp.2.1 pv,hy,ny,count_mul w hN hy Ny,aq_live w Ny nN ny⟩

/-- The same remaining count is used in both observations. -/
theorem bgb_refit (w : rw_marked Q e o f M D P)
    (read : BARead Q e o A B p F a s) (ae : IntrinsicSum Q a e d)
    (read' : BARead Q e o A B p F b t) (be : IntrinsicSum Q b e q)
    (qk : IntrinsicSum Q q k x) : IntrinsicSum Q d k x := by
  have dq := (an_group w).single ((ag_rows w (ba_single w read read').1 am_refl am_refl).mp ae) be
  exact (ag_rows w dq am_refl am_refl).mpr qk

#print axioms bgb_ceiling
#print axioms bgb_live
#print axioms bgb_refit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
