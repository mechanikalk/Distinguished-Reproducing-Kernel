import AbcDirectProbe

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

variable {H U V T : X}

/-- Prime degrees up to H need only be covered when they miss the gap.
    Their common multiplier divides the reading at any positive
    multiple of these degrees, including composite degrees. -/
theorem abc_direct_common (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r)
    (union : AbcDirectUnion Q e o a b c H T)
    (nd : ¬ SameRow Q d o) (data : AbcDirectData Q e o a b c d x y z m s q U)
    (cover : ∀ i, CountPrime Q e o i → (¬ CountDvd Q e o i b) →
      Within Q e o i H → CountDvd Q e o i d) :
    CountDvd Q e o T U := by
  refine (union.2 U data.1.2.2.2.1).mpr ?_
  rintro j _ ⟨i,_,_,_,_,_,_,_,hi,ib,iH,first,jV⟩
  exact cd_trans w jV (abc_direct_chain w base nd first data (cover i hi ib iH))

/-- The residue readings and the divisibility test select exactly
    the same row, and each prime power comes from one degree. -/
theorem abc_direct_identify (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r) (hH : rc_count Q e o H) :
    ∃ T, AbcDirectProbe Q e o a b c n H T ∧ AbcDirectUnion Q e o a b c H T ∧
      (∀ U, AbcDirectProbe Q e o a b c n H U → SameRow Q T U) ∧
      (∀ U, AbcDirectUnion Q e o a b c H U → SameRow Q T U) ∧
      (∀ p j A, CountPrime Q e o p → (¬ SameRow Q j o) → rpow_at Q e o p j A →
        (CountDvd Q e o A T ↔ AbcDirectHit Q e o a b c H A)) ∧
      ∀ d x y z m s q U, (¬ SameRow Q d o) →
        AbcDirectData Q e o a b c d x y z m s q U →
        (∀ i, CountPrime Q e o i → (¬ CountDvd Q e o i b) →
          Within Q e o i H → CountDvd Q e o i d) → CountDvd Q e o T U := by
  obtain ⟨T,probe,union⟩ := abc_direct_probe w base hH
  refine ⟨T,probe,union,fun _ => abc_direct_probe_unique w base.1 (abc_positive w base).1 probe,
    fun _ => abc_direct_union_unique w union,?_,fun _ _ _ _ _ _ _ _ => abc_direct_common w base union⟩
  obtain ⟨V,other,_,test⟩ := abc_direct_union w base hH
  have eq := abc_direct_union_unique w union other
  intro p j A hp nj pj
  exact Iff.trans ⟨fun h => cd_move w h am_refl eq,fun h => cd_move w h am_refl (am_rev eq)⟩
    (test p j A hp nj pj)

#print axioms abc_direct_common
#print axioms abc_direct_identify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
