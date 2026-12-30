import RHContactLawClosure


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}
/-- A single projection of two inputs, using (4) and (5). -/
def JointProjection (Q : X → X → Prop) (x y a b : X) : Prop :=
  ∃ e f i k, Q e e ∧ Q f i ∧ (∀ t, Contact.A Q e t → ¬ Q f t) ∧
    Q k e ∧ Contact.Agree Q f x y ∧ Contact.A Q e a ∧ Contact.A Q e b ∧
    Contact.Agree Q k x a ∧ Contact.Agree Q k y b

/-- Two pairs are read from a common pair, with the final reading
    also obtained from x,y. All intermediate variables are points. -/
def ThreeProjections (Q : X → X → Prop) (o d x y : X) : Prop :=
  ∃ b v a z, JointProjection Q b v o d ∧ JointProjection Q b v a z ∧
    JointProjection Q x y a z

/-- Compare by paths that return the contact table exactly. -/
def ReturnMatch (Q : X → X → Prop) (e x y u v : X) : Prop :=
  ∀ p q, PathReturn Q e p q → ∀ i j,
    ContactPath Q e p x i → ContactPath Q e p u j → (Q i y ↔ Q j v)

theorem pointlaw_edge (h : JointProjection Q x y a b) : PairLink Q x y a b := by
  obtain ⟨e,f,i,k,ee,fi,off,ke,xy,ea,eb,xa,yb⟩ := h
  exact recenter_local ee (transit_edge fi off ke xy ea eb xa yb)

theorem pointlaw_link (h : ThreeProjections Q o d x y) : PairLink Q o d x y := by
  obtain ⟨_,_,_,_,l,m,r⟩ := h
  exact recenter_join (recenter_rev (pointlaw_edge l))
    (recenter_join (pointlaw_edge m) (recenter_rev (pointlaw_edge r)))

theorem pointlaw_stable (link : PairLink Q x y u v)
    (stable : ∀ i j b c, JointProjection Q i j b c →
      (ThreeProjections Q o d i j ↔ ThreeProjections Q o d b c)) :
    ThreeProjections Q o d x y ↔ ThreeProjections Q o d u v :=
  link (ThreeProjections Q o d) (fun e ee f i fi off k r s a b ke rs ea eb ra sb =>
    stable r s a b ⟨e,f,i,k,ee,fi,off,ke,rs,ea,eb,ra,sb⟩)

#print axioms JointProjection
#print axioms ThreeProjections
#print axioms ReturnMatch
#print axioms pointlaw_edge
#print axioms pointlaw_link
#print axioms pointlaw_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
