import RHPencilOne
import RHPencilSeparate
import RHPencilFamily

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


variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- Restricted testing is sufficient for the positive return on
    any axis. In particular, silence there would contradict a hit. -/
theorem pencil_positive (read : ∀ k x t, Q k k → (Contact.Row Q x e ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro k x t kk kx xt
  rcases read k x t kk (.inr kx) xt with quiet|⟨T,m,all⟩
  · obtain ⟨g,f,i,gg,gk,fi,off⟩ := bare_cover bare kk
    rcases read g k k gg (.inr gk) kk with no|⟨T,m,all⟩
    · exact (no k gk kk).elim
    obtain ⟨b,_,kb,hit⟩ := all Q (views_self Q)
    obtain ⟨_,_,p,step⟩ := overlap_move (bare_symmetric bare) gk m ⟨b,kb,hit⟩
    have gx := local_incidence ((p.1.2.2 step x).mpr (local_incidence kx))
    exact (bare_active bare gg fi off (k:=k) (fun h => h k gk kk) gx xt quiet).elim
  exact ⟨T,m,fun S h => (all S h).imp (fun _ line => line.2)⟩

omit bare in
theorem pencil_reference (ej : Q e j) (read : ∀ k x t, Q k k → (Contact.Row Q x e ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
  intro k kk
  rcases read k e j kk (.inl am_refl) ej with quiet|⟨_,_,all⟩
  · exact .inl quiet
  exact .inr ((all Q (views_self Q)).imp (fun _ h => ⟨h.1,h.2.1⟩))

/-- A reference row needs only one ordinary contact. The projection
    equation supplies a unit and a paired action carrying it to that row. -/
theorem pencil_from_hit (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (ij : Q i j)
    (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q i a) ∨ ∃ a, Contact.A Q k a ∧ Q i a) (kk : Q k k) (x : X) :
    (∀ a, Contact.A Q k a → ¬ Q x a) ∨ ∃ a, Contact.A Q k a ∧ Q x a := by
  obtain ⟨e,_,_,ee,ei,_⟩ := bare_cover bare ij
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ei ij
  refine pencil_all bare live ee ?_ kk x
  intro g gg
  rcases test g gg with no|⟨a,ga,ia⟩
  · left
    intro b gb eb
    obtain ⟨a,ba⟩ := p.2.1.1 b
    exact no a ((p.2.1.2.2 ba g).mp gb) ((p.2.2 m ba).mp eb)
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact .inr ⟨b,(p.2.1.2.2 ba g).mpr ga,(p.2.2 m ba).mpr ia⟩

/-- The support decision restricted to one row is precisely enough.
    The family of tables is already recovered by the entry equations. -/
theorem pencil_boundary (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) :
    ((∃ x y, Q x y) ∧ (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a)) ↔
    ∃ e, Q e e ∧ ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  constructor
  · rintro ⟨hit,dec⟩
    obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
    refine ⟨e,ee,?_⟩
    intro k kk
    have vis := pencil_visible bare ret kk e
    exact (dec k e kk (.inr ee)).imp vis.mp (fun no h => no (vis.mpr h))
  rintro ⟨e,ee,fixed⟩
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  have test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
    intro k kk
    rcases fixed k kk with h|n
    · exact .inr ((pencil_visible bare ret kk e).mpr h)
    exact .inl (fun a ka ea => n ((pencil_visible bare ret kk e).mp ⟨a,ka,ea⟩))
  refine ⟨⟨e,e,ee⟩,fun k x kk _ => ?_⟩
  rcases pencil_all bare live ee test kk x with quiet|hit
  · exact .inr (fun ⟨a,ka,xa⟩ => quiet a ka xa)
  exact .inl hit

omit bare in
/-- Compare the two inputs directly, before either solution graph. -/
theorem pencil_forward (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) := by
  obtain ⟨base,i,j,ij,read⟩ := given
  have live := pencil_positive base read
  have test := pencil_reference ij read
  refine ⟨⟨i,j,ij⟩,base,overlap_upgrade base (overlap_entry base live) ?_⟩
  intro k x kk _
  rcases pencil_from_hit base live ij test kk x with quiet|hit
  · exact .inr (fun ⟨a,ka,xa⟩ => quiet a ka xa)
  exact .inl hit

omit bare in
theorem pencil_reverse (prior : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨hit,base,all⟩ := prior
  obtain ⟨e,_,ee,_⟩ := bare_unit base hit
  refine ⟨base,e,e,ee,?_⟩
  intro k x t kk whereAt _
  rcases whereAt with row|kx
  · exact all k x kk (.inr ((row x).mpr (bare_symmetric base x e ((row e).mpr ee))))
  exact all k x kk (.inl kx)

omit bare in
theorem pencil_same_tables :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) ↔
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :=
  ⟨pencil_forward,pencil_reverse⟩


omit bare in
/-- Replacing the original row with any other row that has a contact
    leaves the test valid. Neither the row nor its name is privileged. -/
theorem pencil_any (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) (i : X) :
    ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨_,base,test⟩ := pencil_forward given
  have sym := bare_symmetric base
  intro k x t kk _ _
  obtain ⟨T,m|zero,all⟩ := overlap_expand base test k x kk
  · refine .inr ⟨T,m,?_⟩
    intro S s
    obtain ⟨a,ka,hit⟩ := overlap_hit sym kk (views_product sym m (views_product sym s m))
    exact ⟨a,ka,(all S s a ka).mpr hit,hit⟩
  left
  intro a ka xa
  obtain ⟨_,_,j,_,ja⟩ := (all Q (views_self Q) a ka).mp xa
  exact zero j a ja

#print axioms pencil_positive
#print axioms pencil_reference
#print axioms pencil_from_hit
#print axioms pencil_boundary
#print axioms pencil_forward
#print axioms pencil_reverse
#print axioms pencil_same_tables
#print axioms pencil_any
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
