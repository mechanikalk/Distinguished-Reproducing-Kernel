import RHAffineGroup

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


/-- The unit law for a proposed factor is exactly its support test.
    The second equivalence then gives multiplication at every point. -/
theorem affine_factor (ee : Q e e) (ea : Contact.A Q e a) :
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    (mul a e a ↔ Origin Q a ∨ ∃ t, Q a t) ∧
    (mul a e a ↔ ∀ x, ∃ y, mul a x y) := by
  intro mul
  have classify {x y : X} (h : mul a x y) : Origin Q a ∨ ∃ t, Q a t := by
    rcases h with ⟨blank,_⟩|⟨R,r,name,_⟩
    · exact .inl blank
    obtain ⟨t,_,rt⟩ := overlap_hit (bare_symmetric bare) ee r
    exact .inr ⟨t,(name t).mp rt⟩
  have unit : Origin Q a ∨ (∃ t, Q a t) → mul a e a := by
    rintro (zero|present)
    · exact .inl ⟨zero,zero⟩
    obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee ea present
    exact .inr ⟨R,r,name,name⟩
  refine ⟨⟨classify,unit⟩,?_,?_⟩
  · intro h x
    rcases classify h with zero|⟨i,ai⟩
    · exact ⟨a,.inl ⟨zero,zero⟩⟩
    obtain ⟨y,xy,_⟩ := (pencil_inverse bare ret ee ea ai).1 x
    exact ⟨y,xy⟩
  intro all
  obtain ⟨_,prod⟩ := all e
  exact unit (classify prod)

/-- Evaluating the scalar pairing against the unit is precisely
    projection onto its direction by agreement of readings. -/
theorem affine_value (ee : Q e e) (x z : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    value x e z ↔ Contact.A Q e z ∧ Contact.Agree Q e x z := by
  intro value
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨ez,same⟩
    have read {a b : X} (h : ∀ R, SameViews Q R → (R e a ↔ R e b))
        (t : X) (et : Contact.A Q e t) (at' : Q a t) : Q b t := by
      obtain ⟨R,r,name,_⟩ := pencil_transport bare ret ee et ⟨a,sym _ _ at'⟩
      exact sym _ _ ((name b).mp ((h R r).mp ((name a).mpr (sym _ _ at'))))
    exact ⟨ez,fun t et => ⟨read same t et,read (fun R r => (same R r).symm) t et⟩⟩
  rintro ⟨ez,equal⟩
  refine ⟨ez,?_⟩
  intro R r
  have p := views_paired sym r
  obtain ⟨t,name⟩ := p.1.1 e
  have et := (p.1.2.2 name e).mp (.inl am_refl)
  exact ⟨fun h => (name z).mpr (sym _ _ ((equal t et).mp (sym _ _ ((name x).mp h)))),
         fun h => (name x).mpr (sym _ _ ((equal t et).mpr (sym _ _ ((name z).mp h))))⟩

/-- A projection, whenever it exists, has only one output row. -/
theorem affine_projection_unique (ee : Q e e) (ez : Contact.A Q e z) (ew : Contact.A Q e w)
    (xz : Contact.Agree Q e x z) (xw : Contact.Agree Q e x w) : Contact.Row Q z w :=
  pencil_value_unique bare ret ee x e z w ((affine_value bare ret ee x z).mpr ⟨ez,xz⟩)
    ((affine_value bare ret ee x w).mpr ⟨ew,xw⟩)

/-- Geometric and arithmetic content of the remaining test at a single
    unit. Either implication is proved before invoking a solution. -/
theorem affine_axis (ee : Q e e) :
    (let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
     (∀ a, Contact.A Q e a → mul a e a) ∧
     (∀ k, Q k k → ∃ z, Contact.A Q e z ∧ Contact.Agree Q e k z)) ↔
    (∀ k, Q k k → (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e) := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  constructor
  · rintro ⟨unit,proj⟩ k kk
    obtain ⟨z,ez,kz⟩ := proj k kk
    rcases (affine_factor bare ret ee ez).1.mp (unit z ez) with zero|⟨t,zt⟩
    · right
      intro h
      obtain ⟨a,ka,ea⟩ := (pencil_visible bare ret kk e).mpr h
      obtain ⟨b,eb,kb⟩ := pencil_reciprocal bare live kk ka ea
      exact zero b ((kz b eb).mp kb)
    obtain ⟨b,eb,zb⟩ := pencil_move_hit bare live ee ez zt (.inl am_refl) ee
    exact .inl ((pencil_visible bare ret kk e).mp
      (pencil_reciprocal bare live ee eb ((kz b eb).mpr zb)))
  intro tests
  have test : ∀ k, Q k k →
      (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
    intro k kk
    rcases tests k kk with yes|no
    · exact .inr ((pencil_visible bare ret kk e).mpr yes)
    exact .inl (fun a ka ea => no ((pencil_visible bare ret kk e).mp ⟨a,ka,ea⟩))
  have read := pencil_all bare live ee test ee
  constructor
  · intro a ea
    apply (affine_factor bare ret ee ea).1.mpr
    rcases read a with quiet|⟨t,_,at'⟩
    · left
      intro t at'
      obtain ⟨b,eb,ab⟩ := pencil_move_hit bare live ee ea at' (.inl am_refl) ee
      exact quiet b eb ab
    exact .inr ⟨t,at'⟩
  intro k _
  rcases read k with quiet|⟨t,et,kt⟩
  · obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact ⟨o,.inr (fun ⟨i,_,oi⟩ => zero i oi),
      fun t et => ⟨fun kt => (quiet t et kt).elim,fun ot => (zero t ot).elim⟩⟩
  obtain ⟨z,ez,zt,_⟩ := overlap_represent sym live ee et kt
  exact ⟨z,ez,pencil_agree_hit bare live ee et kt zt⟩

#print axioms affine_factor
#print axioms affine_value
#print axioms affine_projection_unique
#print axioms affine_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
