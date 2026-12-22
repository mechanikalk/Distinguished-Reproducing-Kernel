import OPSilentGain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n x : X}

/-- On count rows the compact diagonal reads the cube of the successor
    of the square. Reflecting the first input gives its inverse. -/
theorem op_dual_read (w : rw_marked Q e o f M D P) (hx : rc_count Q e o x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (nn : am_mul Q e o n n b) (nc : am_mul Q e o n b c) :
    ac_compact Q e o x x c ∧ ∀ y, IntrinsicSum Q x y o →
      ∀ r, ac_partner Q e o y x r ↔ am_mul Q e o c r e := by
  have first : ac_compact Q e o x x c :=
    ⟨a,hs_pair_product w (rc_self w hx) xx,n,b,an_swap w ae,nn,nc⟩
  have live := roc_live w (count_mul w hx hx xx) ae
  have nz := aq_live w nc live (aq_live w nn live live)
  refine ⟨first,?_⟩
  intro y xy r
  refine ⟨?_,fun m => (hs_opposite_cells w (an_swap w xy)).mpr ⟨c,first,.inr m⟩⟩
  intro h
  obtain ⟨t,kt,inv⟩ := (hs_opposite_cells w (an_swap w xy)).mp h
  have tc := ac_compact_unique w kt first
  rcases inv with ⟨to',_⟩|tr
  · exact (nz (am_trans (am_rev tc) to')).elim
  exact am_move w tr tc am_refl am_refl

#print axioms op_dual_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
