import RHPivotColumns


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



/-- The previous rule already rules out different output rows
    for these paths, including for a blank input. -/
theorem pivot_restrict (sym : ∀ x y, Q x y → Q y x)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (gap : ∀ k y t s, Q k t → Q y s → (¬ ∃ i, Q k i ∧ Q y i) →
      ∃ a, ContactPath Q a k y a ∧
      ∀ x u v l m, ContactPath Q a k x u → ContactPath Q a k x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i) (ee : Q e e) :
    ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v := by
  intro y s ys off
  obtain ⟨a,ya,keep⟩ := gap e y e s ee ys off
  refine ⟨a,ya,?_⟩
  intro x u v xu xv
  rcases reach_cases point resolve x with z|⟨i,xi⟩
  · exact fun t => ⟨fun h => (inward_blank xu z t h).elim,fun h => (inward_blank xv z t h).elim⟩
  exact single_unique sym resolve keep xi xu xv

/-- Recover the one-input test for a path with a unique output row. -/
theorem pivot_keep (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (unique : ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) :
    ∀ x u v l m, ContactPath Q a e x u → ContactPath Q a e x v →
        (¬ ∃ j, Contact.A Q l j ∧ Contact.A Q m j ∧ Q u j ∧ Q v j) →
        ¬ ∃ i, Contact.A Q l i ∧ Contact.A Q m i ∧ Q x i := by
  rintro x u v l m xu xv silent ⟨i,li,mi,xi⟩
  obtain ⟨s,us⟩ := single_live xu xi
  obtain ⟨j,uj,send⟩ := pivot_column carry xi us ((xu.1 x).mp (.inl am_refl))
  exact silent ⟨j,send l li,send m mi,uj,(unique x u v xu xv j).mp uj⟩

/-- For every live member of the unit direction one comparison
    repeated twice takes it to the unit up to equality of rows. -/
theorem pivot_unit (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (carry : ∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r)
    (step : ∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u) (ee : Q e e) :
    ∀ y s, Contact.A Q e y → Q y s →
      ∃ a u v, KeepsShared Q a e ∧ ContactPath Q a e y u ∧ ContactPath Q a e u v ∧ Contact.Row Q v e := by
  intro y s ey ys
  rcases ey with same|off
  · have id (x : X) : ContactPath Q e e x x := by
      obtain ⟨_,path⟩ := cover _ _ _ _ ee ee (.inl am_refl) x
      exact incidence_lift (repeat_paired.mpr (sc_refl Q)) rfl rfl path
    exact ⟨e,y,y,sample_identity sym id,id y,id y,same⟩
  obtain ⟨a,ya,unique⟩ := step y s ys off
  obtain ⟨t,at'⟩ := single_live ya ys
  have ae := local_incidence ((ya.1 e).mp (.inr off))
  have keep : KeepsShared Q a e :=
    ⟨cover _ _ _ _ at' ee ae,fun _ _ _ _ _ => single_shared sym resolve
      (pivot_flat sym carry) (pivot_transfer carry) (pivot_keep carry unique) ae ee⟩
  exact ⟨a,a,e,keep,ya,normalize_second sym keep ya ae ys,am_refl⟩

#print axioms pivot_restrict
#print axioms pivot_keep
#print axioms pivot_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
