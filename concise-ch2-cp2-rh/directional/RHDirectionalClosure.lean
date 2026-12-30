import RHDirectionalReverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}


/-- Exactly the directional families obtained by two applications occur.
    No equality of functions or of propositions is used. -/
theorem directional_family (h : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) (ee : Q e e)
    (F : (X → X → Prop) → X → Prop) :
    (∃ x, ∀ S, SameViews Q S → ∀ a, Contact.A Q e a → (F S a ↔ S x a)) ↔
    ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (F S a ↔ ReadThrough Q T (ReadThrough Q S T) e a) := by
  constructor
  · rintro ⟨x,f⟩
    obtain ⟨T,m,r⟩ := h.2 e x ee
    exact ⟨T,m,fun S s a ea => (f S s a ea).trans (r S s a ea)⟩
  rintro ⟨T,t|zero,f⟩
  · obtain ⟨b,eb⟩ := views_row (views_reverse t) e
    obtain ⟨y,by'⟩ := views_row (views_reverse t) b
    exact ⟨y,fun S s a ea => (f S s a ea).trans
      (directional_double (directional_forward h) t eb by' s a)⟩
  obtain ⟨o,_,_,blank,_⟩ := (h.1 e e e).mp ee
  refine ⟨o,?_⟩
  intro S s a ea
  obtain ⟨j,aj⟩ := views_row (views_transpose (views_reverse s)) a
  apply (f S s a ea).trans
  exact ⟨fun ⟨_,_,v,_,va⟩ => (zero v a va).elim,fun oa => (blank j ((aj o).mp oa)).elim⟩

/-- The previous local alternative and the whole commuting-square
    equality are now conclusions. -/
theorem directional_derived (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) := by
  obtain ⟨once,full⟩ := views_criterion.mpr (views_equivalent.mpr (directional_forward given.2))
  exact ⟨given.1,once,full given.1⟩

theorem directional_from_views (h : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  ⟨h.1,directional_iff.mpr (views_equivalent.mp (views_criterion.mp ⟨h.2.1,fun _ => h.2.2⟩))⟩

/-- Agreement on the reference direction for just Q determines
    the two outputs everywhere for every S. -/
theorem directional_unique (h : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) (ee : Q e e)
    (t : SameViews Q T ∨ ∀ i j, ¬ T i j) (r : SameViews Q R ∨ ∀ i j, ¬ R i j)
    (same : ∀ a, Contact.A Q e a →
      (ReadThrough Q T (ReadThrough Q Q T) e a ↔ ReadThrough Q R (ReadThrough Q Q R) e a))
    (s : SameViews Q S) (i j : X) :
    ReadThrough Q T (ReadThrough Q S T) i j ↔ ReadThrough Q R (ReadThrough Q S R) i j := by
  have sym := bare_symmetric h.1
  have old := directional_forward h
  have go {T R : X → X → Prop} (t : SameViews Q T ∨ ∀ i j, ¬ T i j)
      (r : SameViews Q R ∨ ∀ i j, ¬ R i j)
      (same : ∀ a, Contact.A Q e a →
        ReadThrough Q T (ReadThrough Q Q T) e a → ReadThrough Q R (ReadThrough Q Q R) e a)
      (out : ReadThrough Q T (ReadThrough Q S T) i j) :
      ReadThrough Q R (ReadThrough Q S R) i j := by
    rcases t with t|empty
    case inr =>
      obtain ⟨_,_,b,_,bj⟩ := out
      exact (empty b j bj).elim
    have m := views_paired sym t
    obtain ⟨a,ea⟩ := m.1.1 e
    obtain ⟨b,ab⟩ := m.1.1 a
    obtain ⟨w,ew⟩ := m.2.1.1 e
    obtain ⟨v,wv⟩ := m.2.1.1 w
    have bv := (m.2.2 ab wv).mp ((m.2.2 ea ew).mp ee)
    have ev := (m.2.1.2.2 wv e).mp ((m.2.1.2.2 ew e).mp (.inl (fun _ => Iff.rfl)))
    have hit := same v ev ((directional_double old t ea ab (views_self Q) v).mpr bv)
    rcases r with r|empty
    case inr =>
      obtain ⟨_,_,c,_,cv⟩ := hit
      exact (empty c v cv).elim
    have n := views_paired sym r
    obtain ⟨c,ec⟩ := n.1.1 e
    obtain ⟨d,cd⟩ := n.1.1 c
    have dv := (directional_double old r ec cd (views_self Q) v).mp hit
    obtain ⟨k,ik⟩ := m.1.1 i
    obtain ⟨p,kp⟩ := m.1.1 k
    obtain ⟨l,il⟩ := n.1.1 i
    obtain ⟨q,lq⟩ := n.1.1 l
    have mm := repeat_paired.mpr (sc_join (repeat_paired.mp m) (repeat_paired.mp m))
    have nn := repeat_paired.mpr (sc_join (repeat_paired.mp n) (repeat_paired.mp n))
    have row : Contact.Row Q p q := opposed_action (z:=e) (y:=i) old mm nn
      ⟨a,ea,ab⟩ ⟨c,ec,cd⟩ bv dv ⟨k,ik,kp⟩ ⟨l,il,lq⟩
    exact (directional_double old r il lq s j).mpr
      ((views_equal s row j).mp ((directional_double old t ik kp s j).mp out))
  exact ⟨go t r (fun a ea => (same a ea).mp),go r t (fun a ea => (same a ea).mpr)⟩

#print axioms directional_family
#print axioms directional_derived
#print axioms directional_from_views
#print axioms directional_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
