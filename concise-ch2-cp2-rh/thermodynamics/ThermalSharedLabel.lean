import RHProjectionDifference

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

/-- One common label occurs in every direction. Reuse it in the
    second slot throughout the first return. No silence test occurs here. -/
def CommonLabelReturn (Q : X → X → Prop) (b : X) : Prop :=
  (∀ k, Contact.A Q k b) ∧
  ∀ x k t, Q k t ↔ ∃ d z,
    ActiveLink Q x k d b ∧ ActiveLink Q d b x z ∧ Q t z

/-- Symmetry comes from the links alone, before any classification
    of the shared label or use of the local reading equation. -/
theorem thermal_shared_symmetry (ret : CommonLabelReturn Q b) :
    ∀ x y, Q x y → Q y x := by
  intro x y xy
  obtain ⟨d,z,left,right,yz⟩ := (ret.2 x x y).mp xy
  obtain ⟨i,u,l,r,zu⟩ := (ret.2 y y z).mp yz
  obtain ⟨j,v,first,rest⟩ := (ret.2 x z u).mp zu
  have xu := (ret.2 x x u).mpr ⟨j,v,active_join (active_join left right) first,rest⟩
  exact (ret.2 y y x).mpr ⟨i,u,l,r,xu⟩

/-- Every link preserves the reading at a point in all directions. -/
theorem thermal_link_at_common (all : ∀ k, Contact.A Q k t)
    (link : ActiveLink Q x y u v) : Q y t ↔ Q v t :=
  link (fun _ j => Q j t)
    (fun _ _ _ _ _ _ k _ _ _ _ _ _ _ _ _ last => last t (all k))

/-- If the shared label has even one contact, every live row coincides
    with it. No arithmetic or prior existence of a blank is used. -/
theorem thermal_shared_collapse (ret : CommonLabelReturn Q b) (bt : Q b t)
    (py : Q p y) : Contact.Row Q p b := by
  have tb := thermal_shared_symmetry ret b t bt
  obtain ⟨_,_,first,_⟩ := (ret.2 t t b).mp tb
  have bb := (thermal_link_at_common ret.1 first).mp tb
  obtain ⟨_,_,second,_⟩ := (ret.2 p p y).mp py
  have pb := (thermal_link_at_common ret.1 second).mpr bb
  rcases ret.1 p with row|apart
  · exact fun a => (row a).symm
  exact False.elim (apart ⟨b,pb,bb⟩)

/-- One split observation forces the entire shared row to be blank. -/
theorem thermal_shared_origin (ret : CommonLabelReturn Q b)
    (hit : Q p t) (miss : ¬ Q b t) : Origin Q b :=
  fun _ by' => miss ((thermal_shared_collapse ret by' hit t).mp hit)

/-- In a split return the common label is forced by the directions
    alone. Any other common point would be equally blank. -/
theorem thermal_common_iff (ret : CommonLabelReturn Q b)
    (hit : Q p t) (miss : ¬ Q b t) :
    (∀ k, Contact.A Q k a) ↔ Origin Q a := by
  constructor
  · intro all y ay
    have ya := thermal_shared_symmetry ret a y ay
    obtain ⟨_,_,link,_⟩ := (ret.2 y y a).mp ya
    exact thermal_shared_origin ret hit miss a ((thermal_link_at_common all link).mp ya)
  exact fun zero _ => .inr (fun ⟨v,_,av⟩ => zero v av)

#print axioms CommonLabelReturn
#print axioms thermal_shared_symmetry
#print axioms thermal_link_at_common
#print axioms thermal_shared_collapse
#print axioms thermal_shared_origin
#print axioms thermal_common_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
