import RHOverlapSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S H G A B : X → X → Prop}
variable {e x y i j u v t : X}

/-- A shared column carries agreement of the two images from one
    endpoint to the other by comparing the two images of the column. -/
theorem pencil_bridge (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ei : H e i) (ej : A e j) (ij : Contact.Row Q i j)
    (xu : H x u) (xv : A x v) (et : Q e t) (xt : Q x t) :
    Contact.Row Q u v := by
  obtain ⟨a,ta⟩ := p.2.1.1 t
  obtain ⟨b,tb⟩ := q.2.1.1 t
  have ab := (q.2.1.2.2 tb a).mp
    (local_incidence ((p.2.1.2.2 ta t).mp (.inl am_refl)))
  have same := ge_touch (frame_direction.mp ab) (sym _ _ ((p.2.2 ei ta).mp et))
    (sym _ _ ((ij b).mpr ((q.2.2 ej tb).mp et)))
  have uv := (q.1.2.2 xv u).mp (local_incidence ((p.1.2.2 xu x).mp (.inl am_refl)))
  exact ge_touch (frame_direction.mp uv) ((p.2.2 xu ta).mp xt)
    (sym _ _ ((same v).mpr (sym _ _ ((q.2.2 xv tb).mp xt))))

/-- Compare outputs in their common direction. If no contact joins
    them, the bridge rules out a contact between the inputs as well.
    The second input then lies on the reference direction. -/
theorem pencil_live (sym : ∀ x y, Q x y → Q y x)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (xt : Q x t)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ei : H e i) (ej : A e j) (ij : Contact.Row Q i j)
    (xu : H x u) (xv : A x v) : Contact.Row Q u v := by
  have uv := (q.1.2.2 xv u).mp (local_incidence ((p.1.2.2 xu x).mp (.inl am_refl)))
  rcases uv with vu|disjoint
  · exact am_rev vu
  have ex : Contact.A Q e x := by
    right
    rintro ⟨a,ea,xa⟩
    have row := pencil_bridge sym p q ei ej ij xu xv ea xa
    obtain ⟨b,tb⟩ := p.2.1.1 t
    have ub := (p.2.2 xu tb).mp xt
    exact disjoint ⟨b,ub,(row b).mp ub⟩
  obtain ⟨_,_,m,h⟩ := overlap_reach axis sym ee ex xt
  exact overlap_pin axis sym ee m h p q ei ej xu xv ij

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- Agreement at one unit determines every entry. Positive answers
    provide all the information needed about the input row. -/
theorem pencil_pin (ee : Q e e) (r : SameViews Q R) (s : SameViews Q S)
    (agree : ∀ a, R e a ↔ S e a) : ∀ x y, R x y ↔ S x y := by
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  have p := views_paired sym r
  have q := views_paired sym s
  obtain ⟨i,ei⟩ := p.1.1 e
  obtain ⟨j,ej⟩ := q.1.1 e
  have ij : Contact.Row Q i j := fun b => (ei b).symm.trans ((agree b).trans (ej b))
  intro x y
  obtain ⟨u,xu⟩ := p.1.1 x
  obtain ⟨v,xv⟩ := q.1.1 x
  refine (xu y).trans (Iff.trans ?_ (xv y).symm)
  constructor
  · intro uy
    obtain ⟨t,ty⟩ := p.2.1.2.1 y
    have xt := (p.2.2 xu ty).mpr uy
    exact (pencil_live sym axis ee xt p q ei ej ij xu xv y).mp uy
  intro vy
  obtain ⟨t,ty⟩ := q.2.1.2.1 y
  have xt := (q.2.2 xv ty).mpr vy
  exact (pencil_live sym axis ee xt p q ei ej ij xu xv y).mpr vy

/-- A single positive cell determines the entire admissible table.
    Move a unit to its row, apply the preceding result and cancel
    the common change of rows by surjectivity. -/
theorem pencil_cell_unique (r : SameViews Q R) (s : SameViews Q S) (rx : R x y) (sx : S x y) :
    ∀ a b, R a b ↔ S a b := by
  have sym := bare_symmetric bare
  obtain ⟨t,ty⟩ := (views_paired sym r).2.1.2.1 y
  have xt := (ty x).mpr rx
  obtain ⟨e,_,_,ee,ex,_⟩ := bare_cover bare xt
  obtain ⟨_,_,m,h⟩ := overlap_reach (overlap_uniform_of_entry sym ret) sym ee ex xt
  obtain ⟨T,tv,row,_⟩ := views_table sym m
  have same := overlap_equal sym r s (x:=x) (e:=x) (.inl am_refl) rx sx
  have all := pencil_pin bare ret ee (views_product sym tv r) (views_product sym tv s)
    (fun b => (views_through r (row e x h)).trans
      ((same b).trans (views_through s (row e x h)).symm))
  intro a b
  obtain ⟨d,da⟩ := m.1.2.1 a
  exact (views_through r (row d a da)).symm.trans
    ((all d b).trans (views_through s (row d a da)))

#print axioms pencil_bridge
#print axioms pencil_live
#print axioms pencil_pin
#print axioms pencil_cell_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
