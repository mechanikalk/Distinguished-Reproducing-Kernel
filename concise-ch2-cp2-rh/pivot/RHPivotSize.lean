import RHPivotInputs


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



/-- A shared test transports the existence of a disjoint partner.
    If the partner collapsed onto the reference, read the same
    comparison backwards and the original pair would collapse. -/
theorem pivot_neighbor (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ri : Q r i) (ki : Q k i)
    (pair : ∃ y s, Q y s ∧ ¬ ∃ i, Q r i ∧ Q y i) :
    ∃ y s, Q y s ∧ ¬ ∃ i, Q k i ∧ Q y i := by
  obtain ⟨y,s,ys,off⟩ := pair
  obtain ⟨u,t,h,ut⟩ := reach_extend sym reg (.inr off) ys ri ki
  refine ⟨u,t,ut,?_⟩
  rintro ⟨j,kj,uj⟩
  have ku := ge_touch (frame_direction.mp h.1) kj uj
  have edge := normalize_flip h (.inr off)
  have ry := incidence_pin sym (repeat_paired.mpr (sc_refl Q)) rfl ku rfl edge
  exact off ⟨i,ri,(ry i).mp ri⟩

/-- The other tests force an actual disjoint live partner at e
    even when the first-step test has been deleted. -/
theorem pivot_two (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    ∃ y s, Q y s ∧ ¬ ∃ i, Q e i ∧ Q y i := by
  obtain ⟨ee,_,_,_,span,_⟩ := pivot_recover h
  obtain ⟨⟨x,y,i,j,xi,yj,off⟩,sym,_,_,carry,_⟩ := h
  obtain ⟨z,t,s,xt,zt,zs,es⟩ := span _ _ _ _ xi ee
  have reg := pivot_transfer carry
  exact pivot_neighbor sym reg zs es (pivot_neighbor sym reg xt zt ⟨y,j,yj,off⟩)

/-- A single step forces a third distinct live row on the direction.
    Neither uniqueness nor any exchange or coverage law is needed. -/
theorem pivot_middle (sym : ∀ x y, Q x y → Q y x) (ys : Q y s)
    (off : ¬ ∃ i, Q e i ∧ Q y i) (ya : ContactPath Q a e y a) :
    (∃ i, Q a i) ∧ (¬ ∃ i, Q e i ∧ Q a i) ∧ ¬ ∃ i, Q y i ∧ Q a i := by
  have id := repeat_paired.mpr (sc_refl Q)
  have ea := (ya.1 e).mp (.inr off)
  refine ⟨single_live ya ys,?_,?_⟩
  · rintro ⟨i,ei,ai⟩
    have ae := am_rev (ge_touch (frame_direction.mp ea) ei ai)
    have same := incidence_unique sym id rfl rfl (echo_name (am_rev ae) ya)
    exact off ⟨i,ei,(same i).mpr ai⟩
  rintro ⟨i,yi,ai⟩
  have same := ge_touch (frame_direction.mp ((ya.1 y).mp (.inl am_refl))) yi ai
  rcases ya.2 with ⟨blank,_⟩|⟨b,c,l,r⟩
  · exact (blank s ys).elim
  have bc := incidence_pin sym id rfl same rfl (normalize_flip r l.1)
  have ae := incidence_pin sym id rfl bc rfl (normalize_flip l (local_incidence ea))
  exact off ⟨i,(ae i).mp ai,yi⟩

/-- Three disjoint live rows are forced on the unit direction
    before invoking any motion or the selected solution. -/
theorem pivot_three (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a ∧
      ∀ x u v, ContactPath Q a e x u → ContactPath Q a e x v → Contact.Row Q u v) ∧
    (∀ a b x u w z, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    ∃ y a s t, Q e e ∧ Q y s ∧ Q a t ∧
      (¬ ∃ i, Q e i ∧ Q y i) ∧ (¬ ∃ i, Q e i ∧ Q a i) ∧ ¬ ∃ i, Q y i ∧ Q a i := by
  obtain ⟨split,sym,point,resolve,carry,step,check,eq,law⟩ := h
  obtain ⟨y,s,ys,off⟩ := pivot_two (Q:=Q) (e:=e) ⟨split,sym,point,resolve,carry,check,eq,law⟩
  obtain ⟨a,ya,_⟩ := step y s ys off
  obtain ⟨⟨t,at'⟩,ea,sep⟩ := pivot_middle sym ys off ya
  exact ⟨y,a,s,t,single_unit point resolve check,ys,at',off,ea,sep⟩

#print axioms pivot_neighbor
#print axioms pivot_two
#print axioms pivot_middle
#print axioms pivot_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
