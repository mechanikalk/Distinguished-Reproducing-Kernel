import RHOverlapExchange
import RHOverlapRead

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

/-- A repeated evaluation transports the comparison through the
    square of T. This requires only the test on populated axis rows. -/
theorem overlap_square (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (t : SameViews Q T) (s : SameViews Q S) (e a : X) :
    ReadThrough Q T (ReadThrough Q S T) e a ↔ ReadThrough Q (ReadThrough Q T T) S e a := by
  have sym := bare_symmetric bare
  obtain ⟨i,ei⟩ := views_row (views_reverse t) e
  exact (views_through (views_product sym s t) ei).trans
    ((overlap_commute axis bare s t i a).trans
      ((views_through (views_product sym t s) ei).symm.trans
        (views_associate t t s sym e a).symm))

/-- One and the same initial contact makes T work for every comparison.
    Off the reference direction both the calibration and the requested
    reading must use columns of that direction. -/
theorem overlap_seed (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (t : SameViews Q T) (xb : Q x b) (hit : ReadThrough Q T T e b)
    (s : SameViews Q S) (whereAt : Contact.A Q e x ∨ (Contact.A Q e b ∧ Contact.A Q e a)) :
    S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  have u := views_product sym t t
  have p := views_paired sym u
  obtain ⟨y,ey⟩ := p.1.1 e
  have along := (p.1.2.2 ey e).mp (.inl am_refl)
  have yb := (ey b).mp hit
  refine Iff.trans ?_ ((views_through s ey).symm.trans (overlap_square bare axis t s e a).symm)
  rcases whereAt with ex|⟨eb,ea⟩
  · have row := overlap_equal sym (views_self Q) u ex xb hit
    exact views_equal s (x:=x) (y:=y) (fun j => (row j).trans (ey j)) a
  obtain ⟨z,ez,zb,matchAll⟩ := overlap_represent sym axis ee eb xb
  have yz := (p.1.2.2 ey z).mp (local_incidence ez)
  have row := ge_touch (frame_direction.mp yz) zb yb
  exact (matchAll S s a ea).trans (views_equal s row a)

/-- No intermediate table is prescribed. A positive entry alone
    supplies a repeatable table. In particular this also handles an
    input with no known decision procedure for having a contact. -/
theorem overlap_entry (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  intro e x ee ex S s a
  constructor
  · intro xa
    obtain ⟨b,ba⟩ := (views_paired sym s).2.1.2.1 a
    have xb := (ba x).mpr xa
    obtain ⟨T,t,all⟩ := axis e x b ee ex xb
    have u := overlap_full sym ex t all (views_self Q) b
    have hit := (views_right_unit (views_product sym t t) e b).mp
      ((overlap_square bare axis t (views_self Q) e b).mp (u.mp xb))
    exact ⟨T,b,t,xb,hit,(overlap_full sym ex t all s a).mp xa⟩
  rintro ⟨T,b,t,xb,hit,v⟩
  exact (overlap_seed bare axis ee t xb hit s (.inl ex)).mpr v

/-- Recover a uniform witness from the entry equation at a single
    known contact of Q. The column witnessing overlap may vary. -/
theorem overlap_uniform_of_entry (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x t ee ex xt
  obtain ⟨T,b,m,xb,hit,_⟩ := (ret e x ee ex Q (views_self Q) t).mp xt
  refine ⟨T,m,?_⟩
  intro S s
  obtain ⟨a,_,ea⟩ := overlap_hit sym ee (views_product sym m (views_product sym s m))
  exact ⟨a,(ret e x ee ex S s a).mpr ⟨T,b,m,xb,hit,ea⟩,ea⟩

/-- Exact return of all entries along the observed direction, even
    at an arbitrary input whose row is not known to be populated. -/
theorem overlap_propagate (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (s : SameViews Q S) (ea : Contact.A Q e a) :
    S x a ↔ ∃ T b, SameViews Q T ∧ Contact.A Q e b ∧ Q x b ∧
      ReadThrough Q T T e b ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  constructor
  · intro xa
    have p := views_paired sym s
    obtain ⟨b,ba⟩ := p.2.1.2.1 a
    have xb := (ba x).mpr xa
    have eb := (p.2.1.2.2 ba e).mpr ea
    obtain ⟨y,ey,yb,all⟩ := overlap_represent sym axis ee eb xb
    obtain ⟨T,t,test⟩ := axis e y b ee ey yb
    have positive := (overlap_full sym ey t test (views_self Q) b).mp yb
    have hit := (views_right_unit (views_product sym t t) e b).mp
      ((overlap_square bare axis t (views_self Q) e b).mp positive)
    exact ⟨T,b,t,eb,xb,hit,(overlap_full sym ey t test s a).mp ((all S s a ea).mp xa)⟩
  rintro ⟨T,b,t,eb,xb,hit,result⟩
  exact (overlap_seed bare axis ee t xb hit s (.inr ⟨eb,ea⟩)).mpr result

#print axioms overlap_square
#print axioms overlap_seed
#print axioms overlap_entry
#print axioms overlap_uniform_of_entry
#print axioms overlap_propagate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
