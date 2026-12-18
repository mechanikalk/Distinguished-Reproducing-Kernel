import RHRereadOrbit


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



theorem reread_reciprocal (sym : ∀ x y, Q x y → Q y x)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) :
    ∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t := by
  intro k x i xi quiet t xt kt
  obtain ⟨s,ks,xs⟩ := reg _ _ _ _ (sym _ _ kt) xi (local_incidence xt)
  exact quiet s ks xs

theorem reread_agree (sym : ∀ x y, Q x y → Q y x)
    (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k t x y, Q k t → (Contact.Match Q k x k y ↔ Contact.Agree Q k x y) := by
  intro k t x y kt
  constructor
  · intro m i ki
    constructor
    · intro xi
      obtain ⟨_,_,q,h⟩ := orbit k i t x kt (sym _ _ xi) ki
      exact sym _ _ ((m _ _ q i i h h).mp (sym _ _ xi))
    intro yi
    obtain ⟨_,_,q,h⟩ := orbit k i t y kt (sym _ _ yi) ki
    exact sym _ _ ((m _ _ q i i h h).mpr (sym _ _ yi))
  intro eq H G p i j ki kj
  have a := (p.1.2.2 ki k).mp (.inl am_refl)
  have row := sc_row (repeat_paired.mp p) ki kj y
  exact Iff.trans ⟨fun ix => sym _ _ ((eq i a).mp (sym _ _ ix)),
    fun iy => sym _ _ ((eq i a).mpr (sym _ _ iy))⟩ row

theorem reread_blank (sym : ∀ x y, Q x y → Q y x)
    (orbit : ∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x) :
    ∀ k t x a, Q k t → RawRead Q e k x a →
      (Origin Q a ↔ ∀ i, Contact.A Q k i → ¬ Q x i) := by
  intro k t x a kt r
  constructor
  · intro z i ki xi
    obtain ⟨H,G,p,h⟩ := orbit k i t x kt (sym _ _ xi) ki
    obtain ⟨j,ej⟩ := p.1.1 e
    exact z j (sym _ _ ((r.2.1 H G p i j h ej).mp (sym _ _ xi)))
  intro no
  rcases r.2.2 with z|⟨_,_,i,p,h,ix⟩
  · exact z
  exact (no i ((p.1.2.2 h k).mp (.inl am_refl)) (sym _ _ ix)).elim

/-- The local reciprocity test is equivalent to exact recovery of (5)
    in every live direction, and to coverage by paired comparisons. -/
theorem reread_directions (cells : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) :
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k t x y, Q k t → (Contact.Agree Q k x y ↔
      ∀ a, RawRead Q e k x a ↔ RawRead Q e k y a))) ∧
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k x t s, Q k t → Q x s → Contact.A Q k x →
      ∃ H G, Contact.Paired Q H G ∧ H k x)) ∧
    ((∀ k x i, Q e k → Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t) ↔ (∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t)) := by
  obtain ⟨sym,ee,whole⟩ := self_return_iff.mp cells
  have rev := fun h => reread_reciprocal sym (pivot_transfer (reread_columns h))
  have localize := fun h k x i (_ : Q e k) (xi : Q x i) =>
    (show ∀ k x i, Q x i → (∀ t, Contact.A Q k t → ¬ Q x t) →
      ∀ t, Contact.A Q x t → ¬ Q k t from h) k x i xi
  refine ⟨⟨?_,?_⟩,⟨reread_orbit cells,fun h => localize (rev h)⟩,
    ⟨fun q => rev (reread_orbit cells q),localize⟩⟩
  · intro quiet k t x y kt
    exact (reread_agree sym (reread_orbit cells quiet) k t x y kt).symm.trans (reread_equal cells)
  intro rule k x i ek xi no t xt kt
  obtain ⟨a,r⟩ := ((raw_whole sym ee).mp whole).2 k x
  have z : Origin Q a := by
    rcases r.2.2 with z|⟨_,_,j,p,h,jx⟩
    · exact z
    exact (no j ((p.1.2.2 h k).mp (.inl am_refl)) (sym _ _ jx)).elim
  have eq : Contact.Match Q x k x a := by
    intro H G p u v xu _
    refine ⟨?_,fun va => (z v (sym _ _ va)).elim⟩
    intro uk
    obtain ⟨l,lk⟩ := p.2.1.2.1 k
    exact (no l ((p.2.1.2.2 lk k).mpr (.inl am_refl)) ((p.2.2 xu lk).mpr uk)).elim
  exact z t (((rule x i k a xi).mpr ((reread_equal cells).mp eq) t xt).mp kt)

#print axioms reread_reciprocal
#print axioms reread_agree
#print axioms reread_blank
#print axioms reread_directions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
