import BEFiniteCompare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B b h t g : X}

/-- Omitting one further prime preserves the size test at each depth. -/
def BEOne (Q : X → X → Prop) (e o A B : X) : Prop :=
  ∀ b h p g, IntrinsicSum Q e e b → rc_count Q e o h → CountDvd Q e o b h →
    CountPrime Q e o p → ¬ CountDvd Q e o p h → am_mul Q e o p h g →
    ∀ j, BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOFades Q e o (BUCoeff Q e o A B g) j

/-- Remove one prime from the multiplier and apply the preceding
    comparison at the shorter multiplier. If the prime already occurs,
    both masks retain exactly the same local readings. -/
theorem be_finite (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (one : BEOne Q e o A B)
    (two : IntrinsicSum Q e e b) (hh : rc_count Q e o h) (bh : CountDvd Q e o b h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (th : am_mul Q e o t h g) (j : X) :
    BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOFades Q e o (BUCoeff Q e o A B g) j := by
  refine row_count_descent w (fun x => ∀ y, ¬ SameRow Q x o → am_mul Q e o x h y →
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BOFades Q e o (BUCoeff Q e o A B y) j))
    ?_ ht g nt th
  intro x hx ih y nx xy
  have hy := count_mul w hx hh xy
  rcases hs_row_cases w x e with xe|ne
  · have yh := am_congr w xy am_one_left xe am_refl
    exact be_finite_mask w hA hB hh hy (fun _ _ =>
      ⟨fun hit => cd_move w hit am_refl (am_rev yh),fun hit => cd_move w hit am_refl yh⟩) j
  obtain ⟨p,hp,k,hk,pk⟩ := count_prime_factor w hx nx ne
  have nk := fun ko => nx ((am_zero w pk).mpr (.inr ko))
  have kx := cd_drop w hk hp.1 nx (aq_comm w pk (cd_axis w hk)) hp.2.2.1
  obtain ⟨s,hs,kh⟩ := cd_mul w hk hh
  have ps := bhc_assoc w pk kh xy
  refine (ih k hk kx s nk kh).trans ?_
  rcases cd_decide w hp.1 hs with hit|keep
  · refine be_finite_mask w hA hB hs hy ?_ j
    intro q hq
    refine ⟨fun qs => cd_trans w qs ⟨p,hp.1,aq_comm w ps (cd_axis w hs)⟩,?_⟩
    intro qy
    exact (count_euclid w hq hp.1 hs ps qy).elim (fun qp => cd_trans w qp hit) (fun qs => qs)
  have bs := cd_trans w bh (show CountDvd Q e o h s from ⟨k,hk,aq_comm w kh (cd_axis w hh)⟩)
  exact one b s p y two hs bs hp keep ps j

#print axioms BEOne
#print axioms be_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
