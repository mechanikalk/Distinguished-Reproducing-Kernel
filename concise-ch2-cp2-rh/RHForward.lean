import Arithmetic

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {I : Type}

/-- A finite sum of incoming weighted coefficients, allowing even
    omissions and repetitions. Every exact finite row sum is included. -/
def Incoming (Q : X → X → Prop) (e o : X) (A : I → I → X → Prop)
    (v : I → X) (j : I) (y : X) : Prop :=
  ∀ S : X → Prop, S o →
    (∀ i a x b c, A i j a → am_mul Q e o a (v i) x → S b → IntrinsicSum Q b x c → S c) →
    S y

theorem incoming_zero (w : rw_marked Q e o f M D P)
    {A : I → I → X → Prop} {v : I → X} {j : I} {y : X}
    (sum : Incoming Q e o A v j y)
    (null : ∀ i a, A i j a → SameRow Q (v i) o) : SameRow Q y o := by
  refine sum (fun z => SameRow Q z o) am_refl ?_
  intro i a x b c edge mul bo add
  have xo := (am_zero w mul).mpr (.inr (null i a edge))
  have group := an_group w
  exact group.single ((ag_rows w bo xo am_refl).mp add)
    (group.reversible.toProbeSum.zero (ra_origin w) o).1

/-- Each forward edge adjoins one factor. A coefficient fixed by
    such a transfer must vanish at every grade, for arbitrary weights. -/
theorem forward_fixed (w : rw_marked Q e o f M D P)
    (grade : I → X) (A : I → I → X → Prop)
    (count : ∀ i, rc_count Q e o (grade i))
    (step : ∀ i j a, A i j a → IntrinsicSum Q (grade i) e (grade j))
    (v : I → X)
    (fixed : ∀ j, ∃ y, Incoming Q e o A v j y ∧ SameRow Q (v j) y) :
    ∀ j, SameRow Q (v j) o := by
  intro j
  have aux : ∀ i, SameRow Q (grade i) (grade j) → SameRow Q (v i) o := by
    refine rc_induct (count j)
      (fun n => ∀ i, SameRow Q (grade i) n → SameRow Q (v i) o) ?_ ?_
    · intro n no i gi
      obtain ⟨y,sum,vy⟩ := fixed i
      refine am_trans vy (incoming_zero w sum ?_)
      intro k a edge
      have pos := ro_rise w (roc_nonnegative w (count k)) (ro_unit w) (step k i a edge)
      exact (pos.2 (am_trans gi no)).elim
    intro m n _ ih mn i gi
    obtain ⟨y,sum,vy⟩ := fixed i
    refine am_trans vy (incoming_zero w sum ?_)
    exact fun k a edge => ih k (rc_injective w (step k i a edge) mn gi)
  exact aux j am_refl

/-- A reciprocal determinant identity at finite values permits
    neither factor to vanish. -/
theorem reciprocal_nonzero (w : rw_marked Q e o f M D P) {d z : X}
    (dz : am_mul Q e o d z e) : (¬ SameRow Q d o) ∧ (¬ SameRow Q z o) :=
  ⟨fun h => am_one_live w ((am_zero w dz).mpr (.inl h)),
   fun h => am_one_live w ((am_zero w dz).mpr (.inr h))⟩

#print axioms incoming_zero
#print axioms forward_fixed
#print axioms reciprocal_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
