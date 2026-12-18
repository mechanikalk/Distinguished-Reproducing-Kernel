import RHSampleInputs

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


/-- Full return is derived from a representative on each direction,
    first steps across disjoint rows and one contact test at e. -/
theorem sample_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) :=
  ⟨sample_back,fun h => normalize_criterion.mpr (sample_inputs h)⟩

theorem sample_equiv :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) ↔
    Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v) :=
  normalize_criterion.symm.trans sample_criterion

theorem sample_marked :
    (∃ K L, rax_solution Q e K L ∧ DistinctAxis Q e) ↔
    let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, T x y ∧ ¬ T x x) ∧
    (∀ k t x, T k t → ∃ v, Contact.A T k v ∧ Contact.Agree T k x v ∧ (T k x → T v k)) ∧
    (∀ k y t s, T k t → T y s → (¬ ∃ i, T k i ∧ T y i) →
      ∃ a, ContactPath T a k y a ∧ KeepsShared T a k) ∧
    (∀ a b x u w z, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a x u → ContactPath T e b u e →
      ContactPath T e b x w → ContactPath T e a w z → T z e) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v) :=
  normalize_mark.trans (and_congr Iff.rfl (and_congr Iff.rfl sample_equiv))

/-- The archived condition includes its own sign and naming conventions. -/
theorem sample_datum :
    Concise.ContactInput.datum Q ↔ ∃ e, let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, T x y ∧ ¬ T x x) ∧
    (∀ k t x, T k t → ∃ v, Contact.A T k v ∧ Contact.Agree T k x v ∧ (T k x → T v k)) ∧
    (∀ k y t s, T k t → T y s → (¬ ∃ i, T k i ∧ T y i) →
      ∃ a, ContactPath T a k y a ∧ KeepsShared T a k) ∧
    (∀ a b x u w z, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a x u → ContactPath T e b u e →
      ContactPath T e b x w → ContactPath T e a w z → T z e) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v) :=
  hs_exact_criterion.trans (exists_congr (fun _ => sample_marked))


/-- The earlier local check at every live direction follows from
    the selected solution. It is not used in the forward input. -/
theorem sample_recover (h : Q e e ∧ (∃ x y, Q x y ∧ ¬ Q x x) ∧
    (∀ k t x, Q k t → ∃ v, Contact.A Q k v ∧ Contact.Agree Q k x v ∧ (Q k x → Q v k)) ∧
    (∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧ KeepsShared Q a k) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ k s, Q k s → ∀ f i j r, (∀ b, Contact.A Q k b → ¬ Q f b) →
        (∀ b, Contact.A Q k b → ¬ Q i b) → ReturnedCell Q f i j →
        Q r k → Contact.Agree Q r i j) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) := by
  exact live_recover (sample_supply h)

#print axioms sample_criterion
#print axioms sample_equiv
#print axioms sample_marked
#print axioms sample_datum
#print axioms sample_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
