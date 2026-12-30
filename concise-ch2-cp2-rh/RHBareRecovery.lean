import RHBareFixed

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


/-- Once the action is given, pointwise return recovers the
    whole input condition. Neither the geometric hypotheses nor
    the existence of a frame are required on the rival R. -/
theorem bare_recovery (h : Concise.ContactInput.datum Q) :
    let A (T : X → X → Prop) (x y : X) :=
      ∀ p q z, ContactArea (ContactLevel T) x y p z ↔ ContactArea (ContactLevel T) x y q z
    let B (T : X → X → Prop) (x y : X) :=
      ∃ b n, Origin (A T) b ∧ IntrinsicSum (A T) y n b ∧ A T x n
    let ret (T : X → X → Prop) (x y : X) :=
      ((∃ i, T i i) ∧ B T x y) ∨ ((¬ ∃ i, T i i) ∧ A T x y)
    ¬ Equivalent (A Q) (B Q) ∧ Equivalent Q (ret Q) ∧
    ∀ R : X → X → Prop,
      ((Equivalent R (A Q) ∨ Equivalent R (B Q)) ↔
        ((∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) ∧
         Equivalent R (ret R))) ∧
      ((∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) →
        (Concise.ContactInput.datum R ↔ Equivalent R (ret R))) := by
  intro A B ret
  obtain ⟨diff,_,both⟩ := bare_return h
  refine ⟨diff,bare_fixed h,?_⟩
  intro R
  constructor
  · constructor
    · intro alt
      obtain ⟨d,same⟩ := both R alt
      exact ⟨same,bare_fixed d⟩
    rintro ⟨same,fixed⟩
    exact (bare_shared h same).2.2.mp fixed
  intro same
  exact ⟨bare_fixed,fun fixed => (both R ((bare_shared h same).2.2.mp fixed)).1⟩

/-- A known input supplies all the local geometric conditions on
    any rival returning the same action, on its presentation with
    a diagonal contact. No table or scalar mark is provided on R. -/
theorem bare_restore (h : Concise.ContactInput.datum Q) :
    let A (T : X → X → Prop) (x y : X) :=
      ∀ p q z, ContactArea (ContactLevel T) x y p z ↔ ContactArea (ContactLevel T) x y q z
    let B (T : X → X → Prop) (x y : X) :=
      ∃ b n, Origin (A T) b ∧ IntrinsicSum (A T) y n b ∧ A T x n
    let ret (T : X → X → Prop) (x y : X) :=
      ((∃ i, T i i) ∧ B T x y) ∨ ((¬ ∃ i, T i i) ∧ A T x y)
    ∀ R : X → X → Prop, (∀ x y p z, ContactArea (ContactLevel Q) x y p z ↔ ContactArea (ContactLevel R) x y p z) →
    Equivalent R (ret R) →
    ∃ e o f M D P, rw_marked R e o f M D P ∧ DistinctAxis R e ∧
      ContactLevel R e e ∧ (∃ N, rw_marked (ContactLevel R) e o f N D P) := by
  intro A B ret R same fixed
  have d := ((bare_recovery h).2.2 R).2 same |>.mpr fixed
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr d)
  obtain ⟨loop,side⟩ := bare_level w
  exact ⟨e,o,f,M,D,P,w,pin,loop,(bare_transfer w side).1⟩

#print axioms bare_recovery
#print axioms bare_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
