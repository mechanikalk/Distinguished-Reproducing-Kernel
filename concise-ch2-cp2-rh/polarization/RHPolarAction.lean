import RHPolarCross

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

omit ret in
theorem polar_column (r : SameViews Q R)
    (xu : ∀ t, S x t ↔ Q u t) (y : X) :
    ReadThrough Q R (fun a b => S b a) y x ↔ R y u := by
  have sym := bare_symmetric bare
  exact views_through_column r (fun a => (Iff.intro (sym a u) (sym u a)).trans (xu a).symm)

/-- Scaling the first argument scales the reading by the same action.
    Scaling the other argument uses the transpose. -/
theorem polar_actions {e : X} (t : SameViews Q T) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (∀ x y z u a, value x y z → (∀ i, T x i ↔ Q u i) →
      (∀ i, T z i ↔ Q a i) → value u y a) ∧
    (∀ x y z v b, value x y z → (∀ i, T y i ↔ Q v i) →
      (∀ i, T i z ↔ Q b i) → value x v b) := by
  intro value
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have adj := polar_adj bare t
  constructor
  · intro x y z u a h xu za
    refine ⟨((views_paired sym t).1.2.2 za e).mp h.1,?_⟩
    intro R r
    exact (polar_column (S:=T) bare r xu y).symm.trans
      ((h.2 _ (views_product sym r adj)).trans (polar_column (S:=T) bare r za e))
  intro x y z v b h yv zb
  refine ⟨((views_paired sym adj).1.2.2 zb e).mp h.1,?_⟩
  intro R r
  exact (views_through r yv).symm.trans
    ((h.2 _ (views_product sym t r)).trans
      ((overlap_commute live bare t r e z).trans (polar_column (S:=fun a b => T b a) bare r zb e)))

omit ret in
theorem polar_commuting (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (r : SameViews Q R) (s : SameViews Q S)
    (ex : ∀ i, R e i ↔ Q x i) (ea : ∀ i, S e i ↔ Q a i)
    (xu : ∀ i, S x i ↔ Q u i) : ∀ i, R a i ↔ Q u i :=
  fun i => (views_through r ea).symm.trans
    ((overlap_commute live bare s r e i).trans ((views_through s ex).trans (xu i)))

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- A square root of the opposite action cannot agree with its
    transpose even at the reference. Otherwise the image of the
    reference would cancel the squared norm of a perpendicular unit. -/
theorem polar_distinct (zero : Origin Q o) (ee : Q e e) :
    ∃ T, SameViews Q T ∧ ∃ m n, (∀ i, T e i ↔ Q m i) ∧ (∀ i, T i e ↔ Q n i) ∧
      ¬ Contact.Row Q m n := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,ff,off,_⟩ := overlap_perpendicular bare live ee
  obtain ⟨a,neg,nz,_⟩ := projection_opposite bare zero ee
  have ea := polar_axis_link bare live total ee (projection_flip neg)
    (.inl am_refl) (polar_zero_axis zero e) (polar_zero_axis zero e)
  obtain ⟨R,r,ea',_⟩ := pencil_transport bare ret ee ea ((total a).resolve_left nz)
  obtain ⟨T,t,sq⟩ := pencil_square bare ret ee r
  have p := views_paired sym t
  obtain ⟨m,em⟩ := p.1.1 e
  obtain ⟨n,en⟩ := (views_paired sym (polar_adj bare t)).1.1 e
  refine ⟨T,t,m,n,em,en,?_⟩
  intro mn
  have ma : ∀ i, T m i ↔ Q a i :=
    fun i => (views_through t em).symm.trans ((sq e i).symm.trans (ea' i))
  have act := polar_actions (e:=e) bare ret t
  have v := act.2 e e e m m ((pencil_level_one bare ret ee e e).mp ee) em
    (fun i => (en i).trans (mn i).symm)
  exact polar_nonnull bare ret total zero ee ff off ((p.1.2.2 em e).mp (.inl am_refl)) neg
    (act.1 e m m m a v em ma)

#print axioms polar_column
#print axioms polar_actions
#print axioms polar_commuting
#print axioms polar_distinct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
