import AbcDirectChain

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

/-- The two descriptions of the gap determine every output row. -/
theorem abc_direct_all (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) :
    ∃ x y z m s q U, AbcDirectData Q e o a b c d x y z m s q U ∧
      (¬ SameRow Q U o) ∧ CountDvd Q e o U q ∧
      (∃ R, am_mul Q e o r q R ∧ am_mul Q e o s U R) ∧
      (∀ i j k t h g V, AbcDirectData Q e o a b c d i j k t h g V →
        SameRow Q x i ∧ SameRow Q y j ∧ SameRow Q z k ∧ SameRow Q m t ∧
        SameRow Q s h ∧ SameRow Q q g ∧ SameRow Q U V) ∧
      (∀ V W R S, am_mul Q e o c U V → am_mul Q e o s V W →
        am_mul Q e o r z R → am_mul Q e o d R S → Within Q e o R W ∧ Within Q e o W S) ∧
      ∀ l i j k t h g V, (¬ SameRow Q l o) →
        AbcDirectData Q e o a b c l i j k t h g V → CountDvd Q e o d l → CountDvd Q e o U V := by
  obtain ⟨x,y,z,m,s,q,U,data⟩ := abc_direct_data w base hd nd
  obtain ⟨nU,eq⟩ := abc_direct_equal w base nd data
  refine ⟨x,y,z,m,s,q,U,data,nU,abc_direct_dvd w base nd data,eq,?_,
    fun _ _ _ _ => abc_direct_compare w base nd data,
    fun _ _ _ _ _ _ _ _ nl => abc_direct_chain w base nl data⟩
  intro i j k t h g V other
  obtain ⟨xi,yj,zk,UV⟩ := abc_direct_unique w base.2.2.2.1 data.2.1.2.2.2.1 data.1 other.1
  obtain ⟨_,mt,sh⟩ := abc_point_unique w data.2.1 other.2.1 xi yj
  have qg := (am_cancel w base.2.2.2.1 data.2.2.2 other.2.2.2).mpr yj
  exact ⟨xi,yj,zk,mt,sh,qg,UV⟩

#print axioms abc_direct_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
