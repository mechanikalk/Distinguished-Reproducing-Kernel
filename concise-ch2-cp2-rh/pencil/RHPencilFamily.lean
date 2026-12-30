import RHPencilPin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R : X → X → Prop}
variable {e k t x : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- A witness at a single contact reproduces the entire table
    under repeated reading. The two factors coincide. -/
theorem pencil_square (ee : Q e e) (r : SameViews Q R) :
    ∃ T, SameViews Q T ∧ ∀ a b, R a b ↔ ReadThrough Q T T a b := by
  have sym := bare_symmetric bare
  have p := views_paired sym r
  obtain ⟨x,ex⟩ := p.1.1 e
  have along := (p.1.2.2 ex e).mp (.inl am_refl)
  obtain ⟨a,_,hit⟩ := overlap_hit sym ee r
  obtain ⟨T,b,t,xb,sq,_⟩ := (ret e x ee along Q (views_self Q) a).mp ((ex a).mp hit)
  exact ⟨T,t,pencil_cell_unique bare ret r (views_product sym t t) ((ex b).mpr xb) sq⟩

/-- Recover the earlier equality of families using the entry
    equations alone as soon as the original table has a contact. -/
theorem pencil_family (live : ∃ x y, Q x y) :
    ∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y := by
  obtain ⟨_,_,ee,_⟩ := bare_unit bare live
  have sym := bare_symmetric bare
  intro R
  constructor
  · intro r
    obtain ⟨T,t,sq⟩ := pencil_square bare ret ee r
    exact ⟨T,t,sq,fun _ s => overlap_commute (overlap_uniform_of_entry sym ret) bare t s⟩
  rintro ⟨T,t,sq,_⟩
  exact views_congr (views_product sym t t) (fun x y => (sq x y).symm)

/-- A live reference reaches every live point of its direction.
    The table carrying it there is unique on every cell. -/
theorem pencil_transport (kt : Q k t) (kx : Contact.A Q k x) (live : ∃ b, Q x b) :
    ∃ R, SameViews Q R ∧ (∀ b, R k b ↔ Q x b) ∧
      ∀ S, SameViews Q S → (∀ b, S k b ↔ Q x b) → ∀ a b, R a b ↔ S a b := by
  obtain ⟨b,xb⟩ := live
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  obtain ⟨e,_,_,ee,ek,_⟩ := bare_cover bare kt
  obtain ⟨_,_,p,h⟩ := overlap_reach axis sym ee ek kt
  have ex := local_incidence ((p.1.2.2 h x).mpr (local_incidence kx))
  obtain ⟨_,_,q,v⟩ := overlap_reach axis sym ee ex xb
  have m := repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p)) (repeat_paired.mp q))
  obtain ⟨R,r,row,_⟩ := views_table sym m
  have name := row k x ⟨e,h,v⟩
  exact ⟨R,r,name,fun _ s other => pencil_cell_unique bare ret r s ((name b).mpr xb) ((other b).mpr xb)⟩

/-- Existence of a reading in the direction of any live point
    is equivalent to the cell occurring in one admissible table. -/
theorem pencil_visible (kt : Q k t) (x : X) :
    (∃ a, Contact.A Q k a ∧ Q x a) ↔ ∃ R, SameViews Q R ∧ R k x := by
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨a,ka,xa⟩
    obtain ⟨R,r,row,_⟩ := pencil_transport bare ret kt ka ⟨x,sym _ _ xa⟩
    exact ⟨R,r,(row x).mpr (sym _ _ xa)⟩
  rintro ⟨R,r,hit⟩
  have p := views_paired sym r
  obtain ⟨a,ka⟩ := p.1.1 k
  exact ⟨a,(p.1.2.2 ka k).mp (.inl am_refl),sym _ _ ((ka x).mp hit)⟩

#print axioms pencil_square
#print axioms pencil_family
#print axioms pencil_transport
#print axioms pencil_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
