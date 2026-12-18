import RHWeaveRebase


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



/-- The return path and its reverse fix the unit in both orders.
    This yields a two-sided comparison, including the inverse law
    for the columns. It requires no square root of the return. -/
theorem weave_pair (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (p : KeepsShared Q e a) (q : KeepsShared Q e b)
    (ea : ContactPath Q e a e a) (back : ContactPath Q e b a e)
    (eb : ContactPath Q e b e b) (forth : ContactPath Q e a b e) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  have m := shared_send sym p
  have n := shared_send sym q
  have left := inward_both sym ee p.1 (inward_chain m n) ⟨a,ea,back⟩
  have right := inward_both sym ee p.1 (inward_chain n m) ⟨b,eb,forth⟩
  refine ⟨⟨m.1,?_,fun h => h.1⟩,⟨m.2.1,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := n.1 x
    obtain ⟨z,yz⟩ := m.1 y
    exact ⟨y,inward_name yz (am_rev (right.1 ⟨y,xy,yz⟩))⟩
  · intro x
    obtain ⟨y,xy⟩ := n.2.1 x
    obtain ⟨z,yz⟩ := m.2.1 y
    exact ⟨y,shared_name sym yz (am_rev (right.2 ⟨y,xy,yz⟩))⟩
  · intro x y xy k
    refine ⟨xy.1 k,?_⟩
    intro ky
    obtain ⟨z,yz⟩ := n.2.1 y
    exact frame_direction.mpr (am_along (frame_direction.mp (yz.1 k ky))
      (am_rev (left.2 ⟨y,xy,yz⟩)))
  intro x y u v xu yv
  refine ⟨m.2.2.2.2 xu yv,?_⟩
  intro uv
  obtain ⟨r,ur⟩ := n.1 u
  obtain ⟨s,vs⟩ := n.2.1 v
  have xs := (left.1 ⟨u,xu,ur⟩ s).mpr (n.2.2.2.2 ur vs uv)
  exact (rw_column sym (left.2 ⟨v,yv,vs⟩)).mpr xs

/-- Exchange at the unit supplies the opposite order of a return. -/
theorem weave_inverse (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (ea : Contact.A Q e a) (ai : Q a i) :
    Contact.Paired Q (ContactPath Q e a) (SharedColumn Q e a) := by
  obtain ⟨b,j,eb,bj,back⟩ := weave_to_unit flat cover ee ea ai
  have p := keep a i ea ai
  have q := keep b j eb bj
  have first := weave_mark flat reg ee ai ea
  have next := weave_mark flat reg ee bj eb
  obtain ⟨v,bv⟩ := p.1 b
  have ve := check _ _ _ _ _ _ ea eb first back next bv
  have row := ge_touch (frame_direction.mp ((bv.1 e).mp eb)) ee ve
  exact weave_pair sym ee p q first back next (inward_name bv (am_rev row))

/-- Every live aligned pair admits a comparison of the entire
    table. Both slots can be written directly as point paths. -/
theorem weave_pairs (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e)
    (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b) := by
  intro k a t i kt ai ka
  obtain ⟨b,eb⟩ := cover _ _ _ _ kt ai ka e
  obtain ⟨j,bj⟩ := single_live eb ee
  have ka' := weave_reverse flat kt ai ka ee eb
  have p := weave_inverse sym flat reg cover ee check keep ((eb.1 e).mp (.inl am_refl)) bj
  obtain ⟨v,kv⟩ := p.2.1.1 k
  exact ⟨v,incidence_pair sym (weave_id cover kt) p ka' kv⟩

#print axioms weave_pair
#print axioms weave_inverse
#print axioms weave_pairs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
