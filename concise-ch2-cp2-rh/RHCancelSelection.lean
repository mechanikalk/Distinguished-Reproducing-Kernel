import RHCancelCriterion
import RHContactArithmetic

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
variable {H G A B U V R S N T : X → X → Prop}


/-- Changing the presentation of either graph entry by entry preserves
    the solution. The proof needs no equality of functions. -/
theorem cancel_graph {C B : X → X → X → Prop} (s : rax_solution Q e C B)
    (first : ∀ x y a, K x y a ↔ C x y a) (second : ∀ x y b, L x y b ↔ B x y b) :
    rax_solution Q e K L := by
  obtain ⟨o,f,M,D,P,w,c,b⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
    fun x y a => (first x y a).trans (c x y a),fun x y a => (second x y a).trans (b x y a)⟩)

/-- Eliminate the frame, the second mark, and the selected blank
    from the expression for the two graphs. The same S appears in
    opposite slots. Even the name of the pole is quantified locally. -/
theorem cancel_equation (s : rax_solution Q e K L) (loop : Q e e) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
    (∀ x y b, L x y b ↔ ∃ z t o, RawRead Q e y x z ∧ Origin Q o ∧
      IntrinsicSum Q z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))) := by
  intro mul S
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have zero := ra_origin w
  have tests := contact_directions s loop
  obtain ⟨kc,lp⟩ := local_faces w loop tests.2.2.1 k l
  have prod (a x y : X) : am_mul Q e o a x y ↔ mul a x y :=
    contact_multiply tests zero a x y
  have action (z b a : X) :
      (∃ r, ac_shift Q e o z r ∧ am_mul Q e o r b a) ↔ S z b a := by
    constructor
    · rintro ⟨r,⟨c,d,h,p,q⟩,m⟩
      exact ⟨c,d,r,h,(prod _ _ _).mp p,(prod _ _ _).mp q,(prod _ _ _).mp m⟩
    rintro ⟨c,d,r,h,p,q,m⟩
    exact ⟨r,⟨c,d,h,(prod _ _ _).mpr p,(prod _ _ _).mpr q⟩,(prod _ _ _).mpr m⟩
  have blank {i : X} (zi : Origin Q i) : SameRow Q i o :=
    fun t => ⟨fun q => (zi t q).elim,fun q => (zero t q).elim⟩
  constructor
  · intro x y a
    exact (kc x y a).trans (exists_congr (fun z => and_congr Iff.rfl (action z e a)))
  intro x y b
  apply (lp x y b).trans
  constructor
  · rintro ⟨z,t,read,neg,h|⟨h,bo⟩⟩
    · exact ⟨z,t,o,read,zero,neg,.inl ((action _ _ _).mp h)⟩
    exact ⟨z,t,o,read,zero,neg,.inr ⟨(action _ _ _).mp h,fun i q => zero i ((bo i).mp q)⟩⟩
  rintro ⟨z,t,i,read,zi,neg,h⟩
  refine ⟨z,t,read,(ag_rows w am_refl am_refl (blank zi)).mp neg,?_⟩
  rcases h with h|⟨h,zb⟩
  · exact .inl ((action _ _ _).mpr h)
  obtain ⟨r,p,m⟩ := (action _ _ _).mpr h
  exact .inr ⟨⟨r,p,am_move w m am_refl am_refl (blank zi)⟩,blank zb⟩

/-- With point recognition fixed, the remaining tests are necessary
    and sufficient for the two explicit graphs to solve the problem.
    Every candidate solution is tested against the same equation. -/
theorem cancel_selection (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) (loop : Q e e) :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    (∀ x, ∃ u, TestAt Q f e x u) ∧
    ∀ x u, Contact.A Q f x → TestAt Q f e x u → Origin Q u → Origin Q x) ↔
    (let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
    let S (z b a : X) := ∃ c d r, IntrinsicSum Q e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C : X → X → X → Prop := fun x y a => ∃ z, RawRead Q e y x z ∧ S z e a
    let B : X → X → X → Prop := fun x y b => ∃ z t o, RawRead Q e y x z ∧ Origin Q o ∧
      IntrinsicSum Q z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    ∀ K L : X → X → X → Prop, rax_solution Q e K L ↔
      (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) := by
  constructor
  · intro geo
    obtain ⟨_,_,_,_,_,_,_,s,_⟩ := cancel_joint point geo
    obtain ⟨first,second⟩ := cancel_equation s loop
    have chosen := cancel_graph s (fun x y a => (first x y a).symm)
      (fun x y a => (second x y a).symm)
    exact ⟨chosen,fun _ _ => ⟨fun r => rax_same_mark r chosen,
      fun h => cancel_graph chosen h.1 h.2⟩⟩
  intro h
  exact (cancel_criterion.mp ⟨loop,_,_,h.1⟩).2

#print axioms cancel_graph
#print axioms cancel_equation
#print axioms cancel_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
