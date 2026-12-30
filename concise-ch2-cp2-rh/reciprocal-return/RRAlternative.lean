import RRDirect
import RRProbeSplit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- The existing graph and a shifted graph satisfy the *same* exact
    ordered child comparisons. Their parents are both reproduced by
    admissible views. Only one works with the inverse view off the unit. -/
def RRAlternative (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) : Prop :=
  ∀ n c, ro_positive Q e o n → K n n c →
    ∃ u b h l, am_mul Q e o n u e ∧ IntrinsicSum Q u b e ∧
      am_mul Q e o u u h ∧ am_mul Q e o u h l ∧
      RRProbeRule Q e o u b h (fun k j => CutWeight Q e o K k j c) ∧
      RRProbeRule Q e o u b l (RRShifted Q e o K c) ∧
      (∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧ RRReads Q e l T) ∧
      RRRaw Q e n h ∧ (RRRaw Q e n l ↔ SameRow Q n e) ∧
      ∀ m v, IntrinsicSum Q n e m → am_mul Q e o m v e →
        (RRGap Q e o u v l ↔ SameRow Q n e)

theorem rr_alternative (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (view : RRViewLaw Q e o) : RRAlternative Q e o K := by
  intro n c pn rd
  obtain ⟨u,b,h,l,nu,ub,uu,uh,square,cube,agree⟩ := rr_shift_pair w kc pn rd
  have ru := ad_axis w uu
  have rh := am_closed w uu ru
  have rl := am_closed w uh rh
  have raw := (view.2 n pn).2.2.2.2.1
  have test : am_mul Q e o u u l ↔ SameRow Q n e :=
    Iff.trans ⟨fun ul => am_congr w uu ul am_refl am_refl,
      fun hl => am_move w uu am_refl am_refl hl⟩ agree
  exact ⟨u,b,h,l,nu,ub,uu,uh,(rr_probe_rule w ru ub).mpr ⟨rh,square⟩,
    (rr_probe_rule w ru ub).mpr ⟨rl,cube⟩,(view.1 l).mpr rl,
    (raw h).mpr ((rr_initial w pn nu).mpr uu),
    ((raw l).trans (rr_initial w pn nu)).trans test,
    fun _ _ nm mv => (rr_gap_square w pn nm nu mv).trans test⟩

#print axioms RRAlternative
#print axioms rr_alternative

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
