import RHWeaveUnit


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



/-- A unique image row determines the corresponding shared tests. -/
theorem weave_keep (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (unique : ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) :
    ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a := by
  intro a i ea ai
  exact ⟨cover _ _ _ _ ee ai ea,fun _ _ _ _ _ =>
    single_shared sym resolve (pivot_flat sym carry) (pivot_transfer carry)
      (pivot_keep carry (unique a i ea ai)) ea ai⟩

/-- An arbitrary change of live parameters gives the same paths
    as a change based at e. No repeated step has been used. -/
theorem weave_rebase (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (kt : Q k t) (ai : Q a i) (ka : Contact.A Q k a) :
    ∃ b j, Contact.A Q e b ∧ Q b j ∧
      ∀ x u, ContactPath Q k a x u ↔ ContactPath Q e b x u := by
  obtain ⟨b,eb⟩ := cover _ _ _ _ kt ai ka e
  obtain ⟨j,bj⟩ := single_live eb ee
  have line := (eb.1 e).mp (.inl am_refl)
  have ka' := weave_reverse flat kt ai ka ee eb
  exact ⟨b,j,line,bj,normalize_rebase sym (weave_id cover kt) (keep b j line bj) ka'⟩

theorem weave_all (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (unique : ∀ a i, Contact.A Q e a → Q a i → ∀ x u v, ContactPath Q e a x u → ContactPath Q e a x v → Contact.Row Q u v) :
    ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
    ∀ x u v, ContactPath Q k a x u → ContactPath Q k a x v → Contact.Row Q u v := by
  intro k a t i kt ai ka x u v xu xv
  obtain ⟨b,j,eb,bj,h⟩ := weave_rebase sym (pivot_flat sym carry) cover ee
    (weave_keep sym resolve carry cover ee unique) kt ai ka
  exact unique _ _ eb bj _ _ _ ((h x u).mp xu) ((h x v).mp xv)

/-- With functional paths at e, the final comparison of exchange
    can be read through any intermediate point. -/
theorem weave_insert (sym : ∀ x y, Q x y → Q y x)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (keep : ∀ a i, Contact.A Q e a → Q a i → KeepsShared Q e a)
    (check : ∀ a b x u w z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) :
    ∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e := by
  intro a b x u w y v z ea eb xu ue xw yv wz
  rcases cases u with blank|⟨j,uj⟩
  · exact (inward_blank ue blank e ee).elim
  rcases cases x with blank|⟨i,xi⟩
  · exact (inward_blank xu blank j uj).elim
  obtain ⟨k,ak⟩ := weave_active xi xu
  obtain ⟨s,ws⟩ := single_live xw xi
  have live : ∃ t, Q y t := by
    rcases wz.2 with ⟨blank,_⟩|⟨_,_,⟨_,t,_,yt,_⟩,_⟩
    · exact (blank s ws).elim
    exact ⟨t,yt⟩
  obtain ⟨t,yt⟩ := live
  have actual := normalize_rebase sym (weave_id cover yt) (keep a k ea ak) yv
  exact check _ _ _ _ _ _ ea eb xu ue xw ((actual w z).mp wz)

#print axioms weave_keep
#print axioms weave_rebase
#print axioms weave_all
#print axioms weave_insert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
