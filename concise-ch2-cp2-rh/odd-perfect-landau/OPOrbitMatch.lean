import OPOrbitCancel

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

/-- When there are more starting rows than digit words, two
    different starting rows remain in the same interval at
    every index. One full period suffices for the comparison. -/
theorem op_orbit_match (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (na : ¬ SameRow Q a o) (ra : rpow_at Q e o r a p)
    (pe : CongruentCount Q e o z p e) (la : rpow_at Q e o l a b)
    (bz : Smaller Q e o b z) :
    ∃ t u, rc_count Q e o t ∧ Smaller Q e o t z ∧ rc_count Q e o u ∧
      Smaller Q e o u z ∧ (¬ SameRow Q t u) ∧
      ∀ i x y, rc_count Q e o i → OPOrbitRow Q e o r z t i x → OPOrbitRow Q e o r z u i y →
        ∃ d, OPQuarter Q e o l z x d ∧ OPQuarter Q e o l z y d := by
  let F := fun t i d => ∃ x, OPOrbitRow Q e o r z t i x ∧ OPQuarter Q e o l z x d
  have all : ∀ t i, rc_count Q e o t → Smaller Q e o t z → rc_count Q e o i →
      ∃ d, rc_count Q e o d ∧ Smaller Q e o d l ∧ F t i d := by
    intro t i ht _ hi
    obtain ⟨x,row⟩ := op_orbit_row w hr hz ht hi
    obtain ⟨d,hd,dl,xd⟩ := op_orbit_digit w hl nl hz row.1 row.2.1
    exact ⟨d,hd,dl,x,row,xd⟩
  have move : ∀ t i j d, SameRow Q i j → F t i d → F t j d := by
    rintro t i j d ij ⟨x,row,xd⟩
    exact ⟨x,op_orbit_move w row ij,xd⟩
  obtain ⟨t,u,ht,tz,hu,uz,diff,common⟩ := op_word_match w hl nl la hz.1 bz F all move
  refine ⟨t,u,ht,tz,hu,uz,diff,?_⟩
  intro i x y hi tx uy
  have first : ∀ k, rc_count Q e o k → Smaller Q e o k a →
      ∃ d h, F t k d ∧ F u k h ∧ SameRow Q d h := common
  have step : ∀ k j, rc_count Q e o k → IntrinsicSum Q k a j →
      (∃ d h, F t k d ∧ F u k h ∧ SameRow Q d h) →
      ∃ d h, F t j d ∧ F u j h ∧ SameRow Q d h := by
    rintro k j _ kj ⟨d,h,⟨v,kv,vd⟩,⟨s,ks,sh⟩,dh⟩
    exact ⟨d,h,⟨v,op_orbit_period w hr hz ra pe ht kj kv,vd⟩,
      ⟨s,op_orbit_period w hr hz ra pe hu kj ks,sh⟩,dh⟩
  obtain ⟨d,h,⟨v,iv,vd⟩,⟨s,is',sh⟩,dh⟩ := op_orbit_extend w (rpow_count ra) na
    (fun k => ∃ d h, F t k d ∧ F u k h ∧ SameRow Q d h) first step hi
  exact ⟨d,op_quarter_move w vd (op_orbit_single w hz iv tx am_refl) am_refl,
    op_quarter_move w sh (op_orbit_single w hz is' uy am_refl) (am_rev dh)⟩

#print axioms op_orbit_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
