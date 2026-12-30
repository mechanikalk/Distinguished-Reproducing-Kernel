import RHActSweep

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


/-- Compare an arbitrary pair of columns of nonzero area with
    its image. The equation is a z = b p. No power, preferred
    basis, inverse, selected table or observation test occurs here. -/
def AreaResponse (Q : X → X → Prop) (x y p z : X) :=
  ∃ e o f M D P u v i j a b, rw_marked Q e o f M D P ∧ ¬ Origin Q a ∧
      wa Q e f o u v a ∧
      ChartBack Q e o true x y u i ∧ ChartBack Q e o true x y v j ∧ wa Q e f o i j b ∧
      ∃ t, am_mul Q e o a z t ∧ am_mul Q e o b p t

/-- A single answer already exhibits a frame on the input.
    This implication also applies to a competing input relation. -/
theorem act_frame (answer : AreaResponse Q x y p z) :
    ∃ e K L, rax_solution Q e K L := by
  obtain ⟨e,o,f,M,D,P,_,_,_,_,_,_,w,_⟩ := answer
  obtain ⟨k,l⟩ := area_agreement w
  exact ⟨e,_,_,rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k,l⟩)⟩

/-- All representable tables are recovered from one area comparison.
    The partner reverses the opposed response wherever it is live. -/
theorem act_geometry (s : rax_solution Q e K L) :
    let C := AreaResponse Q
    let B := fun x y p z => ∃ o n, Origin Q o ∧ IntrinsicSum Q x n o ∧
      (((∀ t r, C n y t r ↔ Origin Q r) ∧ Origin Q z) ∨
       (¬ (∀ t r, C n y t r ↔ Origin Q r) ∧ C n y z p))
    (∀ x y p z, C x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ x y p z, B x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z) ∧
    ∀ i U V, rax_solution Q i U V ↔
      (∀ p z, B i i p z ↔ Origin Q z) ∧
      (∀ x y a, U x y a ↔ C x y i a) ∧ (∀ x y a, V x y a ↔ B x y i a) := by
  intro C B
  have first (x y p z : X) : C x y p z ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y p z :=
    (act_sweep s x y p z).2.symm
  have second (x y p z : X) : B x y p z ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y p z := by
    apply Iff.trans _ ((act_single s).1 x y p z)
    refine exists_congr (fun _ => exists_congr (fun n => and_congr Iff.rfl
      (and_congr Iff.rfl ?_)))
    have vanish : (∀ t r, C n y t r ↔ Origin Q r) ↔
        (∀ t r, CellAction Q (CalFirst (Contact.Agree Q)) n y t r ↔ Origin Q r) :=
      ⟨fun a t r => (first n y t r).symm.trans (a t r),
        fun a t r => (first n y t r).trans (a t r)⟩
    exact or_congr (and_congr vanish Iff.rfl)
      (and_congr (not_congr vanish) (first n y z p))
  refine ⟨first,second,?_⟩
  intro i U V
  apply (act_all s i U V).trans
  exact and_congr
    ⟨fun a p z => (second i i p z).trans (a p z),
      fun a p z => (second i i p z).symm.trans (a p z)⟩
    (and_congr
      ⟨fun a x y z => (a x y z).trans (first x y i z).symm,
        fun a x y z => (a x y z).trans (first x y i z)⟩
      ⟨fun a x y z => (a x y z).trans (second x y i z).symm,
        fun a x y z => (a x y z).trans (second x y i z)⟩)

#print axioms AreaResponse
#print axioms act_frame
#print axioms act_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
