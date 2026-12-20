import OPGapReduce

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

/-- The least set of triples containing (u,0,1) and closed
    under exchange and the two additive reflections. -/
def OPGapGenerated (Q : X → X → Prop) (e o u v k : X) : Prop :=
  ∀ T : X → X → X → Prop,
    (∀ a b c, rc_count Q e o a → SameRow Q b o → SameRow Q c e → T a b c) →
    (∀ a b c, rc_count Q e o b → T a b c → T b a c) →
    (∀ a b c y z, rc_count Q e o a → rc_count Q e o b → rc_count Q e o c →
      rc_count Q e o y → rc_count Q e o z → Smaller Q e o c z →
      OPGapStep Q e o a b c y z → T a b c → T a y z) →
    T u v k

theorem op_gap_seed (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (vo : SameRow Q v o) (hk : rc_count Q e o k) :
    OPGapState Q e o u v k ↔ SameRow Q k e := by
  obtain ⟨i,_,kk⟩ := cd_mul w hk hk
  have uv : am_mul Q e o u v o :=
    am_move w (am_zero_right w (cd_axis w hu)) am_refl (am_rev vo) am_refl
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  apply (op_gap_read w kk uv (zero o).1).trans
  constructor
  · intro oe
    have ie := (an_group w).single oe (zero e).1
    exact (factor_one w hk hk (am_move w kk am_refl am_refl ie)).1
  intro ke
  exact (ag_rows w am_refl am_refl (am_rev (am_congr w kk am_one_left ke ke))).mp (zero e).1

/-- The whole quadratic relation is forced by additive generation.
    For completeness descend on k, exchanging the gaps if needed. -/
theorem op_gap_generation (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (hk : rc_count Q e o k) :
    OPGapState Q e o u v k ↔ OPGapGenerated Q e o u v k := by
  constructor
  · intro state T seed swap step
    refine row_count_descent w (fun j => ∀ a b, rc_count Q e o a → rc_count Q e o b →
      OPGapState Q e o a b j → T a b j) ?_ hk u v hu hv state
    intro j hj ih a b ha hb rel
    have go (x y : X) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
        (bound : Within Q e o x y) (atj : OPGapState Q e o x y j) : T x y j := by
      rcases hs_row_cases w x o with xo|nx
      · have je := (op_gap_seed w hy xo hj).mp (op_gap_swap w hy atj)
        exact swap y x j hx (seed y x j hy xo je)
      obtain ⟨c,g,hc,hg,gj,prev,next⟩ := op_gap_reduce w two hx nx hy hj bound atj
      exact step x c g y j hx hc hg hy hj gj next (ih g hg gj x c hx hc prev)
    rcases op_bound w ha hb with ab|⟨i,hi,_,bi⟩
    · exact go a b ha hb ab rel
    exact swap b a j ha (go b a hb ha ⟨i,hi,bi⟩ (op_gap_swap w hb rel))
  intro generated
  exact generated (OPGapState Q e o)
    (fun _ _ _ ha bo ce => (op_gap_seed w ha bo (count_move w (count_one w) (am_rev ce))).mpr ce)
    (fun _ _ _ hb rel => op_gap_swap w hb rel)
    (fun _ _ _ _ _ ha hb hc hy hz _ step => (op_gap_transport w ha hb hc hy hz step).mp)

#print axioms OPGapGenerated
#print axioms op_gap_seed
#print axioms op_gap_generation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
