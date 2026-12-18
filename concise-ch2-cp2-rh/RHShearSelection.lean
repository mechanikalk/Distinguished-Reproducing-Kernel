import RHShearDatum
import RHShearTables

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


/-- A common marked solution transports every marked solution,
    including those with different normalization. -/
theorem shear_shared (s : rax_solution Q e K L) (t : rax_solution R e K L)
    (i : X) (U V : X → X → X → Prop) :
    rax_solution Q i U V ↔ rax_solution R i U V := by
  have pass {A B : X → X → Prop} (a : rax_solution A e K L) (b : rax_solution B e K L)
      (u : rax_solution A i U V) : rax_solution B i U V := by
    obtain ⟨left,right⟩ := act_same_links a u
    exact (hs_input_faces u).mpr (((hs_input_faces a).mp b).imp
      (fun h x y => (h x y).trans (left x y)) (fun h x y => (h x y).trans (right x y)))
  exact ⟨pass s t,pass t s⟩

theorem shear_faces (s : rax_solution Q e K L) (loop : Q e e) :
    let S (x y : X) := ∃ b n, Origin Q b ∧ IntrinsicSum Q y n b ∧ Q x n
    ∀ R : X → X → Prop, rax_solution R e K L ↔ Equivalent R Q ∨ Equivalent R S := by
  intro S R
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨a,b⟩ := (au_pair w k l).resolve_left
    (fun h => (hs_face_order s).1 ((h.1 e e).mp loop))
  have eq : Equivalent S (Links K) := fun x y =>
    (bare_opposite w (fun _ _ => Iff.rfl) x y).symm.trans (b x y)
  apply (hs_input_faces s).trans
  exact ⟨fun h => h.elim (fun d => .inr (fun x y => (d x y).trans (eq x y).symm))
    (fun d => .inl (fun x y => (d x y).trans (a x y).symm)),
    fun h => h.elim (fun d => .inr (fun x y => (d x y).trans (a x y)))
      (fun d => .inl (fun x y => (d x y).trans (eq x y)))⟩

/-- The original formal datum is the only hypothesis. Every
    admissible unit is accounted for, both face graphs are fixed,
    and precisely the two presentations give this entire answer. -/
theorem shear_selection (h : Concise.ContactInput.datum Q) :
    let T := ContactLevel Q
    let S (x y : X) := ∃ b n, Origin T b ∧ IntrinsicSum T y n b ∧ T x n
    let step (x y p z : X) := ∃ a, ContactProduct T x y p a ∧ IntrinsicSum T p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    let B (x y p z : X) := (T x y ∧ Origin T z) ∨
      (¬ T x y ∧ ∃ b n, Origin T b ∧ IntrinsicSum T x n b ∧ C n y z p)
    let pair (i : X) (U V : X → X → X → Prop) := T i i ∧
      (∀ x y z, U x y z ↔ C x y i z) ∧ (∀ x y z, V x y z ↔ B x y i z)
    (∀ x y p z, ContactArea T x y p z ↔ C x y p z) ∧
    (∀ x y p, ∃ a, ∀ z, C x y p z ↔ Contact.Row T z a) ∧
    (∀ i, (∃ U V, rax_solution Q i U V) ↔ T i i) ∧
    (∀ i U V, rax_solution Q i U V ↔ pair i U V) ∧
    ∀ R : X → X → Prop, (Equivalent R T ∨ Equivalent R S) ↔
      (Concise.ContactInput.datum R ∧ ∀ i U V, rax_solution R i U V ↔ pair i U V) := by
  intro T S step C B pair
  obtain ⟨either,off,e,pin,joint⟩ := shear_input h
  have side : (∀ k x, Contact.Row T x k ↔ Contact.A T k x ∧ Contact.Agree T k x k) ∨
      (∀ b n u, Origin T b → IntrinsicSum T n u b → ¬ T n u) := .inr (fun b n u z nu edge => off ⟨n,b,u,z,nu,edge⟩)
  obtain ⟨total,action,_⟩ := shear_cubic joint side
  obtain ⟨units,tables⟩ := shear_tables joint side
  have loop := (shear_common joint).2.1
  obtain ⟨K,L,s⟩ := (units e).mpr loop
  have faces := shear_faces s loop
  have original := (faces Q).mpr either
  refine ⟨action,total,?_,fun i U V => (shear_shared original s i U V).trans (tables i U V),?_⟩
  · intro i
    exact (exists_congr fun U => exists_congr fun V => shear_shared original s i U V).trans (units i)
  intro R
  constructor
  · intro face
    have r := (faces R).mpr face
    have d := (hs_exact_decode s pin R ((hs_input_faces s).mp r)).2.2
    exact ⟨d,fun i U V => (shear_shared r s i U V).trans (tables i U V)⟩
  rintro ⟨_,same⟩
  exact (faces R).mp ((same e K L).mpr ((tables e K L).mp s))

#print axioms shear_shared
#print axioms shear_faces
#print axioms shear_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
