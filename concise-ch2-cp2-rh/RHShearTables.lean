import RHShearCubic
import RHActDual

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


/-- The two actions are expressed by the same iterate. The partner
    has a blank output at contact and reverses the opposed action
    elsewhere. The proof keeps the pole case explicit. -/
theorem shear_actions (s : rax_solution Q e K L) (loop : Q e e) :
    let step (x y p z : X) := ∃ a, ContactProduct Q x y p a ∧ IntrinsicSum Q p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    let B (x y p z : X) := (Q x y ∧ Origin Q z) ∨
      (¬ Q x y ∧ ∃ b n, Origin Q b ∧ IntrinsicSum Q x n b ∧ C n y z p)
    Equivalent Q (Links L) ∧
    (∀ x y p z, C x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ x y p z, B x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z) := by
  intro step C B
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have side : Equivalent Q (Links L) :=
    ((hs_input_faces s).mp s).resolve_left (fun a => (hs_face_order s).1 ((a e e).mp loop))
  have first (x y p z : X) : C x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z := by
    obtain ⟨⟨r,c,xr,rc⟩,power⟩ := bare_cubic w loop x y
    obtain ⟨n,xn,_⟩ := (an_group w).inverse x
    exact (shear_iteration w loop x y p z).symm.trans
      ((power r c xr rc p z).trans ((act_cubic_at w k l xn xr rc).1 p z).symm)
  refine ⟨side,first,?_⟩
  intro x y p z
  have pole := (side x y).trans (act_links s x y).2
  constructor
  · rintro (⟨edge,blank⟩|⟨off,b,n,zero,neg,hit⟩)
    · exact (pole.mp edge p z).mpr blank
    rcases act_dual s n x y b zero (an_swap w neg) with ⟨_,all⟩|⟨_,_,inv⟩
    · exact (off (pole.mpr all)).elim
    exact (inv z p).mp ((first n y z p).mp hit)
  intro h
  obtain ⟨n,neg,_⟩ := (an_group w).inverse x
  rcases act_dual s n x y o (ra_origin w) (an_swap w neg) with ⟨_,all⟩|⟨_,live,inv⟩
  · exact .inl ⟨pole.mpr all,(all p z).mp h⟩
  exact .inr ⟨fun edge => live (pole.mp edge),o,n,ra_origin w,neg,
    (first n y z p).mpr ((inv z p).mpr h)⟩

/-- All possible normalizations and every entry at each of them.
    Neither the perpendicular motion nor a test pair occurs in the answer. -/
theorem shear_tables (joint : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ z, ContactArea Q e f e z ↔
      ∀ u v k l i j, ContactColumn Q e f u i → ContactColumn Q e f v j →
        ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l e t)
    (side : (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∨
      (∀ b n u, Origin Q b → IntrinsicSum Q n u b → ¬ Q n u)) :
    let step (x y p z : X) := ∃ a, ContactProduct Q x y p a ∧ IntrinsicSum Q p a z
    let C (x y p z : X) := ∃ a b, step x y p a ∧ step x y a b ∧ step x y b z
    let B (x y p z : X) := (Q x y ∧ Origin Q z) ∨
      (¬ Q x y ∧ ∃ b n, Origin Q b ∧ IntrinsicSum Q x n b ∧ C n y z p)
    (∀ i, (∃ U V, rax_solution Q i U V) ↔ Q i i) ∧
    ∀ i U V, rax_solution Q i U V ↔ Q i i ∧
      (∀ x y z, U x y z ↔ C x y i z) ∧ (∀ x y z, V x y z ↔ B x y i z) := by
  intro step C B
  obtain ⟨loop,K,L,s⟩ := contact_direction_iff.mp (shear_direction joint side)
  obtain ⟨links,first,second⟩ := shear_actions s loop
  refine ⟨fun i => (act_locus s).trans (links i i).symm,?_⟩
  intro i U V
  apply (act_all s i U V).trans
  exact and_congr ((links i i).trans (act_links s i i).2).symm
    (and_congr
      ⟨fun a x y z => (a x y z).trans (first x y i z).symm,
        fun a x y z => (a x y z).trans (first x y i z)⟩
      ⟨fun a x y z => (a x y z).trans (second x y i z).symm,
        fun a x y z => (a x y z).trans (second x y i z)⟩)

#print axioms shear_actions
#print axioms shear_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
