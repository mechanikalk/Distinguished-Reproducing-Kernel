import RHBiExample
import RHTableClosure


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
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- All theorems on the signed homogeneous forms and an explicit joint
    instance. Compact and interior packets require no radical hypothesis. -/
def BiGeometry (Q : X → X → Prop) (e o f : X) :=
  (∀ (ι : Type) (I : ι → Prop) H (Y : ι → X × X),
    IndexSum Q o I H → (∀ i, I i → Aligned Q e (Y i).1) →
      (BiIndependent Q e o I Y ↔ BiLaws Q e o true I H Y) ∧
      (∀ U x, PacketSpan Q e o I Y U → hs_form Q e o false U U x → ro_positive Q e o x →
        (BiIndependent Q e o I Y ↔ BiLaws Q e o false I H Y)) ∧
      ∀ sign, (∀ A, ¬ PacketRadical Q e o sign I Y A) →
        (BiIndependent Q e o I Y ↔ BiLaws Q e o sign I H Y)) ∧
  (∃ (I : X × X → Prop), ∃ H, IndexSum Q o I H ∧
      I (e,o) ∧ I (o,e) ∧ I (o,f) ∧
      (∀ i, I i → i = (e,o) ∨ i = (o,e) ∨ i = (o,f)) ∧
      BiIndependent Q e o I (fun i => i) ∧
      ∀ sign, BiLaws Q e o sign I H (fun i => i))

theorem bi_geometry (w : rw_marked Q e o f M D P) : BiGeometry Q e o f := by
  refine ⟨?_,bi_example w⟩
  intro ι I H Y sum ry
  obtain ⟨a,b⟩ := bi_faces w sum ry
  exact ⟨a,b,fun _ nr => bi_domain w sum ry nr⟩

theorem bi_member (sol : rax_solution Q e K L) :
    ∃ o f, Origin Q o ∧ hs_member K L (BiGeometry Q e o f) := by
  obtain ⟨o,f,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨o,f,ra_origin w,(hs_member_rule sol _).mp (bi_geometry w)⟩

/-- Directly on the normalized input, without a naming condition. -/
theorem bi_table (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ f i, Q f i → (∀ t, Contact.A Q e t → ¬ Q f t) →
    ∀ d k t p s q x y, Q d e → Q k e →
      Contact.Agree Q f t p → Contact.Agree Q f s q → Contact.Agree Q f x y →
      Contact.Agree Q e t s → Contact.Agree Q e p q →
      Contact.Match Q d t e x → Contact.Match Q d s k x →
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) :
    ∃ K L o f, rax_solution Q e K L ∧ Origin Q o ∧ hs_member K L (BiGeometry Q e o f) := by
  obtain ⟨_,K,L,s⟩ := normalize_criterion.mpr (table_inputs h)
  obtain ⟨o,f,z,g⟩ := bi_member s
  exact ⟨K,L,o,f,s,z,g⟩

/-- On the original marked presentation the member is carried by the
    very same pair selected by the table proof. -/
theorem bi_select (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ f i, T f i → (∀ t, Contact.A T e t → ¬ T f t) →
    ∀ d k t p s q x y, T d e → T k e →
      Contact.Agree T f t p → Contact.Agree T f s q → Contact.Agree T f x y →
      Contact.Agree T e t s → Contact.Agree T e p q →
      Contact.Match T d t e x → Contact.Match T d s k x →
      (Contact.Match T d p e y ↔ Contact.Match T d q k y)) :
    let C := PathCompact Q e
    let B := PathPartner Q e
    rax_solution Q e C B ∧ ∃ o f, Origin Q o ∧ hs_member C B (BiGeometry Q e o f) := by
  have s := (table_select (Q:=Q) (e:=e) h).1
  exact ⟨s,bi_member s⟩

theorem bi_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X),
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Origin Q o ∧
      hs_member (PathCompact Q e) (PathPartner Q e) (BiGeometry Q e o f) ∧ BiGeometry Q e o f := by
  obtain ⟨X,Q,e,_,h⟩ := table_exists
  obtain ⟨s,o,f,z,m⟩ := bi_select (Q:=Q) (e:=e) h
  exact ⟨X,Q,e,o,f,s,z,m,hs_member_read m⟩

#print axioms BiGeometry
#print axioms bi_geometry
#print axioms bi_member
#print axioms bi_table
#print axioms bi_select
#print axioms bi_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
