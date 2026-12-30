import RHWeaveAxis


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



/-- Taking the intermediate pair to be the anchor recovers the
    former exchange rule, even before testing whether e is live. -/
theorem weave_old (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) :
    ∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e :=
  fun a b x u w z ea eb xu ue xw wz =>
    via a b x u w e a z ((ea.1 e).mp (.inl am_refl)) ((eb.1 e).mp (.inl am_refl))
      xu ue xw ea wz

/-- The specialization of exchange at the unit tests only one
    column after a return through an arbitrary intermediate pair. -/
theorem weave_loop (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i)
    (eb : Contact.A Q e b) (bj : Q b j) (back : ContactPath Q e b a e)
    (xu : ContactPath Q e a x u) (bz : ContactPath Q x u b z) :
    Q z e :=
  via a b e a b x u z ea eb (weave_mark flat reg ee ai ea) back
    (weave_mark flat reg ee bj eb) xu bz

/-- Transport the second proposed output on the first route back
    to the axis. Both endpoints hit e, hence they have the same
    row. Reading the comparison backwards gives equality at x. -/
theorem weave_live (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e)
    (ea : Contact.A Q e a) (ai : Q a i) (xt : Q x t)
    (xu : ContactPath Q e a x u) (xv : ContactPath Q e a x v) :
    Contact.Row Q u v := by
  obtain ⟨b,j,eb,bj,back⟩ := weave_to_unit flat cover ee ea ai
  obtain ⟨s,us⟩ := single_live xu xt
  obtain ⟨k,vk⟩ := single_live xv xt
  obtain ⟨z,bz⟩ := cover _ _ _ _ xt us ((xu.1 x).mp (.inl am_refl)) b
  obtain ⟨r,_,_,br,zr⟩ := weave_route sym flat reg ((xv.1 x).mp (.inl am_refl)) vk bj bz
  have ze := weave_loop flat reg ee via ea ai eb bj back xu bz
  have re := weave_loop flat reg ee via ea ai eb bj back xv br
  have same := ge_touch (frame_direction.mp ((zr.1 z).mp (.inl am_refl))) ze re
  have uv := (xv.1 u).mp ((xu.1 u).mpr (.inl am_refl))
  have rev := weave_reverse flat us vk uv ze zr
  exact incidence_unique sym (repeat_paired.mpr (sc_refl Q)) rfl rfl (echo_name (am_rev same) rev)

theorem weave_unique (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (via : ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) :
    ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v := by
  intro a i ea ai x u v xu xv
  rcases cases x with blank|⟨t,xt⟩
  · exact fun j => ⟨fun h => (inward_blank xu blank j h).elim,fun h => (inward_blank xv blank j h).elim⟩
  exact weave_live sym flat reg cover ee via ea ai xt xu xv

#print axioms weave_old
#print axioms weave_loop
#print axioms weave_live
#print axioms weave_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
