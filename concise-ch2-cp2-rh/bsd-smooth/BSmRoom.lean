import BQrReturn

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

/-- At an arbitrarily late square, the very next row can be prime.
    This supplies an actual spacing with which to test the marks. -/
theorem bsm_room (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b) :
    ∃ a s p, rc_count Q e o a ∧ Within Q e o b a ∧ am_mul Q e o a a s ∧
      CountPrime Q e o p ∧ IntrinsicSum Q a e p ∧ Within Q e o p s := by
  obtain ⟨r,z,p,hr,br,rr,hp,large,pz⟩ := bqr_room w hb
  obtain ⟨a,ha,ap⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ra : Within Q e o r a := by
    obtain ⟨j,hj,rp|pr⟩ := rc_distance w hr hp.1
    · exact bqh_back w ap ⟨j,hj,rp⟩
        (fun eq => large ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩)
    exact (large ⟨j,hj,pr⟩).elim
  obtain ⟨s,_,aa⟩ := cd_mul w ha ha
  obtain ⟨c,_,rc⟩ := cd_mul w hr ha
  have zs := within_trans w (be_mono w hr ra rr rc)
    (be_mono w ha ra (aq_comm w rc (cd_axis w ha)) aa)
  exact ⟨a,s,p,ha,within_trans w br ra,aa,hp,ap,within_trans w pz zs⟩

#print axioms bsm_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
