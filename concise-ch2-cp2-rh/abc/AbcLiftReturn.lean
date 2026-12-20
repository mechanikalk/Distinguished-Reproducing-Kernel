import AbcLiftFront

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

variable {F : X}

/-- Only pairs surviving every high odd degree test are counted.
    This still includes pairs with no such representation. -/
def AbcLiftRemaining (Q : X → X → Prop) (e o F : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ N T, rc_count Q e o N ∧ (¬ SameRow Q N o) ∧ rc_count Q e o T ∧ (¬ SameRow Q T o) ∧
      ∀ Y x y l L, rc_count Q e o Y → Smaller Q e o T Y →
        IntrinsicSum Q k e l → IntrinsicSum Q l e L →
        AbcLiftObstruction Q e o L N x y → ¬ AbcParcelFront Q e o F Y x y k

theorem abc_lift_iff (w : rw_marked Q e o f M D P)
    (base : AbcParcelBase Q e o h a b c v F)
    (four : am_mul Q e o h h u) (hF : rc_count Q e o F) (nF : ¬ SameRow Q F o) :
    AbcUniform Q e o ↔ AbcLiftRemaining Q e o F := by
  constructor
  · intro all k hk nk
    obtain ⟨T,hT,nT,absent⟩ := abc_parcel_forward w base.1 hF nF all k hk nk
    exact ⟨e,T,count_one w,am_one_live w,hT,nT,fun Y x y _ _ hY TY _ _ _ => absent Y x y hY TY⟩
  intro remaining
  refine abc_parcel_backward w base hF nF ?_
  intro k hk nk
  obtain ⟨N,B,hN,nN,hB,_,none⟩ := remaining k hk nk
  obtain ⟨l,L,A,kl,lL,hA,nA,hard⟩ := abc_lift_front w base.1 four hF nF hk hN nN
  obtain ⟨T,AB⟩ := (an_group w).reversible.toProbeSum.total A B
  refine ⟨T,count_add w hA hB AB,abc_add_live w hA hB nA AB,?_⟩
  intro Y x y hY TY hit
  have AY := abc_smooth_above w hA hY ⟨B,hB,AB⟩ TY
  have BY := abc_smooth_above w hB hY ⟨A,hA,an_swap w AB⟩ TY
  exact none Y x y l L hY BY kl lL (hard Y x y hY AY hit) hit

#print axioms AbcLiftRemaining
#print axioms abc_lift_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
