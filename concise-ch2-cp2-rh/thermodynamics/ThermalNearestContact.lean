import ThermalContactFloor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Minimize squared radius over all points in contact with any
    member. The point need not itself belong to the collection. -/
def NearestContact (Q : X → X → Prop) (e o : X) (V' : X → Prop) (u p : X) : Prop :=
  (∃ y, V' y ∧ Q y u) ∧ ap_value Q e o u u p ∧
    ∀ y z t, V' y → Q y z → ap_value Q e o z z t → RadialLe Q e o p t

/-- At a collection with a unique positive scalar peak, every nearest
    contact is the inverse of that peak. The contact uniquely identifies
    the row it touches as well. -/
theorem thermal_nearest_contact (w : rw_marked Q e o f M D P) (ee : Q e e)
    {V' : X → Prop} (top : RadiusPeak Q e o V' d m)
    (only : ∀ y i, V' y → ap_value Q e o y y i → SameRow Q i m → SameRow Q y d)
    (pd : ro_positive Q e o d) (dd : am_mul Q e o d d m)
    (du : am_mul Q e o d u e) :
    ∃ p, am_mul Q e o u u p ∧ am_mul Q e o m p e ∧ ro_positive Q e o p ∧
      Q d u ∧ NearestContact Q e o V' u p ∧
      (∀ z t, NearestContact Q e o V' z t → SameRow Q z u ∧ SameRow Q t p) ∧
      ∀ y, V' y → (Q y u ↔ SameRow Q y d) := by
  have pu := inverse_positive w pd du
  obtain ⟨p,uu,_⟩ := am_total w (am_star_axis w (ro_self w pu.1)) u
  have diag := norm_pair_axis w (p:=u) ⟨u,ro_self w pu.1,uu⟩
  have mp := aq_quad w du du dd uu am_one_left
  have cmp := fun {y z t i} (vy : V' y) (yz : Q y z)
      (yy : ap_value Q e o y y i) (zz : ap_value Q e o z z t) =>
    thermal_contact_floor w ee yy zz yz (top.2.2 _ _ vy yy) (ro_times w pd pd dd) mp
  obtain ⟨hit,tie⟩ := thermal_contact_tie w ee pd du uu
  refine ⟨p,uu,mp,ro_times w pu pu uu,hit,⟨⟨d,top.1,hit⟩,diag,?_⟩,?_,?_⟩
  · intro y z t vy yz zz
    obtain ⟨_,yy,_⟩ := ap_total w y y
    exact (cmp vy yz yy zz).1
  · rintro z t ⟨⟨y,vy,yz⟩,zz,least⟩
    obtain ⟨i,yy,_⟩ := ap_total w y y
    obtain ⟨pt,eq⟩ := cmp vy yz yy zz
    obtain ⟨g,ng,tg⟩ := least d u p top.1 hit diag
    have tp := (rc_add_zero w (thermal_gap_vanishes w tg ng pt am_refl)).mp tg
    have yd := only _ _ vy yy (eq tp)
    exact ⟨tie _ ((yd z).mp yz) (ap_compat w zz am_refl am_refl tp),tp⟩
  intro y vy
  obtain ⟨i,yy,_⟩ := ap_total w y y
  exact ⟨fun yu => only _ _ vy yy ((cmp vy yu yy diag).2 am_refl),
    fun yd => (yd u).mpr hit⟩

#print axioms NearestContact
#print axioms thermal_nearest_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
