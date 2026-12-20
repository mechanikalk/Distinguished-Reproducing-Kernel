import AbcParcelCross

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

variable {H W K : X}

/-- One collection of divisors for the entire support. Each input up
    to H is a member of the collection times a count no larger than W.
    The code recovers that member alone. -/
def AbcParcelCover (Q : X → X → Prop) (e o s H W K : X) : Prop :=
  ∃ S : X → Prop, AbcSmoothCodes Q e o K S ∧
    ∀ a, AbcSmooth Q e o s a → Within Q e o a H →
      ∃ x, S x ∧ AbcParcelFactor Q e o W x a

theorem abc_parcel_unit (w : rw_marked Q e o f M D P)
    (hK : rc_count Q e o K) (nK : ¬ SameRow Q K o)
    (hW : rc_count Q e o W) (nW : ¬ SameRow Q W o)
    (edge : SameRow Q s e ∨ SameRow Q H e) : AbcParcelCover Q e o s H W K := by
  have he := count_one w
  have le {y : X} (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o) : Within Q e o e y := by
    obtain ⟨u,hu,ue⟩ := (rc_cases hy).resolve_left ny
    exact ⟨u,hu,an_swap w ue⟩
  refine ⟨fun x => SameRow Q x e,⟨fun x _ => SameRow Q x e,?_,
    fun _ _ _ _ xe ye _ => am_trans xe (am_rev ye)⟩,?_⟩
  · intro x xe
    exact ⟨o,rc_null am_refl,⟨K,hK,nK,((an_group w).reversible.toProbeSum.zero
      (ra_origin w) K).1⟩,xe⟩
  rintro a ⟨ha,na,support⟩ aH
  have ae : SameRow Q a e := by
    rcases edge with se|He
    · refine (hs_row_cases w a e).resolve_right ?_
      intro ne
      obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ne
      obtain ⟨v,hv,pv⟩ := support p hp pa
      exact hp.2.2.1 (factor_one w hp.1 hv (am_move w pv am_refl am_refl se)).1
    obtain ⟨u,hu,au⟩ := aH
    exact count_bound_antisymm w ⟨u,hu,(ag_rows w am_refl am_refl He).mp au⟩ (le ha na)
  exact ⟨a,ae,ha,e,he,le hW nW,am_one_right w (cd_axis w ha)⟩

#print axioms AbcParcelCover
#print axioms abc_parcel_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
