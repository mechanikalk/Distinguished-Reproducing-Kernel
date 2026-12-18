import RHProjectionDifference
import RHDirectionalSelection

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

/-- On a single direction two rows of admissible tables agree on
    every column if they share even one contact, wherever it lies. -/
theorem overlap_equal (sym : ∀ x y, Q x y → Q y x)
    (s : SameViews Q S) (r : SameViews Q R) (ex : Contact.A Q e x)
    (xa : S x a) (ea : R e a) : ∀ b, S x b ↔ R e b := by
  have p := views_paired sym s
  have q := views_paired sym r
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ej⟩ := q.1.1 e
  have ei := (p.1.2.2 xi e).mp ex
  have ij := (q.1.2.2 ej i).mp (local_incidence ei)
  have row := ge_touch (frame_direction.mp ij) ((xi a).mp xa) ((ej a).mp ea)
  exact fun b => (xi b).trans ((row b).trans (ej b).symm)

/-- An admissible table has a positive entry on the unit's direction. -/
theorem overlap_hit (sym : ∀ x y, Q x y → Q y x) (ee : Q e e) (r : SameViews Q R) :
    ∃ a, Contact.A Q e a ∧ R e a := by
  have p := views_paired sym r
  obtain ⟨a,ea⟩ := p.2.1.1 e
  exact ⟨a,(p.2.1.2.2 ea e).mp (.inl am_refl),(ea e).mp ee⟩

theorem overlap_full (sym : ∀ x y, Q x y → Q y x) (ex : Contact.A Q e x)
    (t : SameViews Q T) (all : ∀ S, SameViews Q S →
      ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (s : SameViews Q S) : ∀ b, S x b ↔ ReadThrough Q T (ReadThrough Q S T) e b := by
  obtain ⟨a,xa,ea⟩ := all S s
  exact overlap_equal sym s (views_product sym t (views_product sym s t)) ex xa ea

/-- The first comparison alone moves the reference to the given row
    in two applications, up to equality of complete rows. -/
theorem overlap_move (sym : ∀ x y, Q x y → Q y x) (ex : Contact.A Q e x)
    (t : SameViews Q T)
    (hit : ∃ a, Q x a ∧ ReadThrough Q T (ReadThrough Q Q T) e a) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨a,xa,ea⟩ := hit
  have u := views_product sym t (views_product sym (views_self Q) t)
  have row := overlap_equal sym (views_self Q) u ex xa ea
  exact ⟨_,_,views_paired sym u,fun b => (row b).symm⟩

/-- The original direction rule supplies overlap even without a
    decision about which points have contacts. -/
theorem overlap_back (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  have sym := bare_symmetric bare
  obtain ⟨T,t|zero,test⟩ := read e x ee
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,(test S s a ea).mpr hit,hit⟩
  left
  have quiet : ∀ b, Contact.A Q e b → ¬ Q x b := by
    intro b eb xb
    obtain ⟨_,_,j,_,jb⟩ := (test Q (views_self Q) b eb).mp xb
    exact zero j b jb
  intro a xa
  obtain ⟨E,f,i,EE,Ee,fi,off⟩ := bare_cover bare ee
  obtain ⟨U,u|blank,all⟩ := read E e EE
  · have v := views_product sym u (views_product sym (views_self Q) u)
    have hit := overlap_hit sym EE v
    obtain ⟨b,Eb,bhit⟩ := hit
    obtain ⟨_,_,p,move⟩ := overlap_move sym Ee u ⟨b,(all Q (views_self Q) b Eb).mpr bhit,bhit⟩
    have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
    exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
  obtain ⟨_,_,j,_,je⟩ := (all Q (views_self Q) e Ee).mp ee
  exact blank j e je

#print axioms overlap_equal
#print axioms overlap_hit
#print axioms overlap_full
#print axioms overlap_move
#print axioms overlap_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
