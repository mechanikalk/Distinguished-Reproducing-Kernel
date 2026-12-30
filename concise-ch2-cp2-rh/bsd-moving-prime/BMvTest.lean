import BMvUniform
import BMvReverse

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

/-- One successful column at each late endpoint suffices. Conversely,
    the same cut on n/p works for every retained column. -/
theorem bmv_equiv (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hi : rc_count Q e o i) (hd : rc_count Q e o d) (de : IntrinsicSum Q d e s)
    (gap : BMvGap Q e o A B h d s t) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BMvSome Q e o A B h i t) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BMvAll Q e o A B h i) := by
  obtain ⟨G,path⟩ := bo_supply (F:=BUCoeff Q e o A B h) hi
  have back : BMvSome Q e o A B h i t → BOFades Q e o (BUCoeff Q e o A B h) i :=
    fun pick => ⟨G,path,bmv_reverse w hA hB mask path hd de gap pick⟩
  have one := fun good => bmv_some w hA hB mask nh hi good ht nt
  have all := bmv_all (i:=i) w hA hB mask
  exact ⟨⟨fun fade => one (all fade),back⟩,⟨all,fun good => back (one good)⟩⟩

#print axioms bmv_equiv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
