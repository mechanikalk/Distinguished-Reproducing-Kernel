import RHUnitRowCriterion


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

/-- Both graphs are written directly in terms of contact and the
    projections. The second graph includes the pole convention. -/
theorem unitrow_formula (s : rax_solution Q e K L) (ee : Q e e) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b) := by
  intro add mul S C B
  have h := unitrow_equiv.mp (recenter_all s ee)
  have joint := unitrow_joint.mp h
  have run := unitrow_run joint ee
  have sym := unitrow_symmetry joint
  have val (x y z : X) : RawRead Q e y x z ↔ Contact.A Q e z ∧ Contact.Match Q y x e z :=
    ⟨fun r => ⟨r.1,r.2.1⟩,fun t => raw_of_match sym ee run t.1 t.2⟩
  obtain ⟨o,_,_,zo,_⟩ := hs_exact_equations s
  have plus (a x y : X) : IntrinsicSum Q a x y ↔ add a x y :=
    ⟨fun r => ⟨o,zo,(recenter_sum s ee o a x y zo).mpr r⟩,
      fun ⟨p,zp,r⟩ => (recenter_sum s ee p a x y zp).mp r⟩
  have cube (z b a : X) :
      (∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a) ↔ S z b a :=
    exists_congr (fun c => exists_congr (fun _ => exists_congr
      (fun _ => and_congr (plus e z c) Iff.rfl)))
  obtain ⟨first,second⟩ := cancel_equation s ee
  constructor
  · intro x y a
    apply (first x y a).trans
    apply exists_congr
    intro z
    exact ⟨fun r => ⟨((val x y z).mp r.1).1,((val x y z).mp r.1).2,(cube z e a).mp r.2⟩,
      fun r => ⟨(val x y z).mpr ⟨r.1,r.2.1⟩,(cube z e a).mpr r.2.2⟩⟩
  intro x y b
  apply (second x y b).trans
  refine exists_congr (fun z => exists_congr (fun t => exists_congr (fun p => ?_)))
  have eq := and_congr (plus z t p) (or_congr (cube t b e)
    (and_congr (cube t e p) (Iff.rfl (a:=Origin Q b))))
  exact ⟨fun r => ⟨((val x y z).mp r.1).1,((val x y z).mp r.1).2,r.2.1,eq.mp r.2.2⟩,
    fun r => ⟨(val x y z).mpr ⟨r.1,r.2.1⟩,r.2.2.1,eq.mpr r.2.2.2⟩⟩

/-- Literal contact observations and full solutions give the same
    ordered graphs. No naming convention is used here. -/
theorem unitrow_graphs (s : rax_solution Q e K L) (ee : Q e e) :
    let add (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S z e a
    let B (x y b : X) := ∃ z t o, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ x y z, hs_dual C x y z ↔ B x y z) ∧
    (∀ x y z, hs_dual B x y z ↔ C x y z) := by
  intro add mul S C B
  obtain ⟨first,second⟩ := unitrow_formula s ee
  have sol : rax_solution Q e C B :=
    cancel_graph s (fun x y a => (first x y a).symm) (fun x y b => (second x y b).symm)
  obtain ⟨_,_,_,_,_,_,_,unique,_⟩ := hs_exact_equations sol
  exact ⟨sol,fun _ _ => ⟨fun t => rax_same_mark t sol,fun g => cancel_graph sol g.1 g.2⟩,
    unique,hs_group_duality sol⟩

#print axioms unitrow_formula
#print axioms unitrow_graphs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
