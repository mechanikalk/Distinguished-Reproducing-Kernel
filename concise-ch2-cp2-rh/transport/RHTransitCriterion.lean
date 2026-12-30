import RHTransitValue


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

theorem transit_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b) :=
  ⟨fun sol => ⟨(table_necessary sol).1,(table_necessary sol).2.1,(transit_value sol).1⟩,
   fun h => normalize_criterion.mpr (transit_inputs h)⟩

theorem transit_equiv :
    ((∀ k x y, (k = e ∨ ∃ t, Q k t) →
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
      (Contact.Match Q d p e y ↔ Contact.Match Q d q k y)) ↔
    (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b) :=
  table_criterion.symm.trans transit_criterion

theorem transit_marked :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ a b, Contact.A T e a → Contact.A T e b →
      (T e b ↔ ProjectionLink T e a e a b) :=
  table_marked.trans (and_congr Iff.rfl (and_congr Iff.rfl transit_equiv))

theorem transit_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    (∀ k x y, (k = e ∨ ∃ t, T k t) →
      ∃ u v, RawRead T k k u u ∧ RawRead T k u k v ∧
      (T y x ↔ RawRead T e v u e) ∧
      ∀ H G, Contact.Paired T H G → ∀ i j a, H x i → G y j →
        ((Contact.A T k a ∧ Contact.Match T i j k a) ↔ RawRead T k v u a)) ∧
    (∀ x y, ∃ k i j, T k i ∧ ¬ T k j ∧ Contact.Agree T k x y) ∧
    ∀ a b, Contact.A T e a → Contact.A T e b →
      (T e b ↔ ProjectionLink T e a e a b) :=
  hs_exact_criterion.trans (exists_congr (fun _ => transit_marked))

/-- Every increment on the marked axis works on the whole state.
    Agreement is preserved and reflected at every live direction. -/
theorem transit_add (h : (∀ k x y, (k = e ∨ ∃ t, Q k t) →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H x i → G y j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    (∀ x y, ∃ k i j, Q k i ∧ ¬ Q k j ∧ Contact.Agree Q k x y) ∧
    ∀ a b, Contact.A Q e a → Contact.A Q e b →
      (Q e b ↔ ProjectionLink Q e a e a b)) :
    (∃ o, Origin Q o) ∧
    ∀ o a, Origin Q o → Contact.A Q e a →
      (∀ x y, ProjectionLink Q e o a x y ↔ IntrinsicSum Q a x y) ∧
      (∀ x, ∃ y, ProjectionLink Q e o a x y) ∧
      (∀ y, ∃ x, ProjectionLink Q e o a x y) ∧
      (∀ x y z, ProjectionLink Q e o a x y → ProjectionLink Q e o a x z → Contact.Row Q y z) ∧
      ∀ k i x y u v, Q k i → ProjectionLink Q e o a x u → ProjectionLink Q e o a y v →
        (Contact.Agree Q k x y ↔ Contact.Agree Q k u v) := by
  have sol := transit_criterion.mpr h
  have add := (transit_value sol).2
  obtain ⟨_,_,_,s⟩ := sol
  obtain ⟨z,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have g := an_group w
  have p := g.reversible.toProbeSum
  refine ⟨⟨z,g.origin⟩,?_⟩
  intro o a blank ea
  have val (x y : X) := add o a x y blank ea
  refine ⟨val,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨y,h⟩ := p.total a x
    exact ⟨y,(val x y).mpr h⟩
  · intro y
    obtain ⟨x,h⟩ := g.reversible.onto a y
    exact ⟨x,(val x y).mpr h⟩
  · intro x y z xy xz
    exact g.single ((val x y).mp xy) ((val x z).mp xz)
  intro k i x y u v ki xu yv
  have live : ¬ Origin Q k := fun z => z i ki
  have left := (val x u).mp xu
  have right := (val y v).mp yv
  exact (frame_directional w.1).trans (Iff.trans
    ⟨fun same => p.compatible live (fun _ _ => Iff.rfl) same left right,
      g.reversible.back live left right⟩ (frame_directional w.1).symm)

#print axioms transit_criterion
#print axioms transit_equiv
#print axioms transit_marked
#print axioms transit_datum
#print axioms transit_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
