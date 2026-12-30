import RHActDecode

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


/-- A competing relation with exactly the same area response
    supplies its own frame. No admissibility premise on R is needed. -/
theorem act_rival (s : rax_solution Q e K L) (same : ∀ x y p z, AreaResponse Q x y p z ↔ AreaResponse R x y p z) :
    Equivalent R (Links K) ∨ Equivalent R (Links L) := by
  obtain ⟨p,_,left,_⟩ := act_total s e e e
  have answer := (act_geometry s).1 e e e p
  obtain ⟨_,U,_,t⟩ := act_frame ((same e e e p).mp (answer.mpr ((left p).mpr am_refl)))
  have common : Equivalent (Links K) (Links U) := by
    intro x y
    apply (act_first s x y).symm.trans
    apply Iff.trans _ (act_first t x y)
    exact ⟨fun a p q z => (same x y p z).symm.trans
        ((a p q z).trans (same x y q z)),
      fun a p q z => (same x y p z).trans
        ((a p q z).trans (same x y q z).symm)⟩
  have both := act_overlap s t (.inl common)
  exact ((hs_input_faces t).mp t).imp
    (fun h x y => (h x y).trans (both.1 x y).symm)
    (fun h x y => (h x y).trans (both.2 x y).symm)

/-- On the entire type of binary relations, precisely the two
    relations read from a single action reproduce it. -/
theorem act_fiber (s : rax_solution Q e K L) :
    let A (x y : X) := ∀ p q z, AreaResponse Q x y p z ↔ AreaResponse Q x y q z
    let B (x y : X) := ∃ o n, Origin A o ∧ IntrinsicSum A x n o ∧ A n y
    ¬ Equivalent A B ∧ (Equivalent Q A ∨ Equivalent Q B) ∧
    ∀ R : X → X → Prop, (∀ x y p z, AreaResponse Q x y p z ↔ AreaResponse R x y p z) ↔
      (Equivalent R A ∨ Equivalent R B) := by
  intro A B
  obtain ⟨a,b⟩ := act_decode s
  have into {T : X → X → Prop} (d : Equivalent T (Links K) ∨ Equivalent T (Links L)) :
      Equivalent T A ∨ Equivalent T B :=
    d.imp (fun h x y => (h x y).trans (a x y).symm)
      (fun h x y => (h x y).trans (b x y).symm)
  refine ⟨fun eq => (hs_face_order s).1
    ((a e e).mp ((eq e e).mpr ((b e e).mpr (hs_face_order s).2))),
    into ((hs_input_faces s).mp s),?_⟩
  intro R
  refine ⟨fun same => into (act_rival s same),?_⟩
  intro d
  have side : Equivalent R (Links K) ∨ Equivalent R (Links L) :=
    d.imp (fun h x y => (h x y).trans (a x y)) (fun h x y => (h x y).trans (b x y))
  have t := (hs_input_faces s).mpr side
  exact fun x y p z => ((act_geometry s).1 x y p z).trans
    (((act_presentation s side x y p z).1).trans ((act_geometry t).1 x y p z).symm)

/-- The input datum is recovered on every relation with the
    selected area response. The only input proof concerns Q. -/
theorem act_closed (h : Concise.ContactInput.datum Q) :
    let A (x y : X) := ∀ p q z, AreaResponse Q x y p z ↔ AreaResponse Q x y q z
    let B (x y : X) := ∃ o n, Origin A o ∧ IntrinsicSum A x n o ∧ A n y
    ¬ Equivalent A B ∧ (Equivalent Q A ∨ Equivalent Q B) ∧
    ∀ R : X → X → Prop,
      ((∀ x y p z, AreaResponse Q x y p z ↔ AreaResponse R x y p z) ↔ (Equivalent R A ∨ Equivalent R B)) ∧
      ((∀ x y p z, AreaResponse Q x y p z ↔ AreaResponse R x y p z) → Concise.ContactInput.datum R) := by
  intro A B
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨diff,self,test⟩ := act_fiber s
  exact ⟨diff,self,fun R => ⟨test R,
    fun same => (hs_exact_decode s pin R (act_rival s same)).2.2⟩⟩

#print axioms act_rival
#print axioms act_fiber
#print axioms act_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
