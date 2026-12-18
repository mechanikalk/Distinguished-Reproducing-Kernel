import RHPolarReturn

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

/-- Test the second equality on the square of each unit axis.
    Both x and a lie on that same axis. In the empty case, testing
    just those columns suffices to prove the entire row blank. -/
theorem polar_local (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)) ∧
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) := by
  obtain ⟨hit,bare,read⟩ := given
  have sym := bare_symmetric bare
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
    intro e x ee ex
    obtain ⟨T,t|zero,test⟩ := read e x ee ex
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
    obtain ⟨U,u|blank,all⟩ := read E e EE Ee
    · have v := views_product sym u (views_product sym (views_self Q) u)
      have hit := overlap_hit sym EE v
      obtain ⟨b,Eb,bhit⟩ := hit
      obtain ⟨_,_,p,move⟩ := overlap_move sym Ee u ⟨b,(all Q (views_self Q) b Eb).mpr bhit,bhit⟩
      have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
      exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
    obtain ⟨_,_,j,_,je⟩ := (all Q (views_self Q) e Ee).mp ee
    exact blank j e je

  have live := overlap_populated axis
  have total := (affine_status bare live hit).mp (fun _ _ ee ex => overlap_axis_decide axis ee ex)
  exact ⟨⟨hit,bare,overlap_entry bare live⟩,fun x =>
    (total x).elim (fun h => .inr (fun ⟨i,xi⟩ => h i xi)) Or.inl⟩

/-- In the reverse implication, first establish the entire reading
    for each live axis row, then restrict to columns on its axis. -/
theorem polar_extend (entries : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a))
    (rows : ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) := by
  obtain ⟨hit,bare,ret⟩ := entries
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  refine ⟨hit,bare,?_⟩
  intro e x ee ex
  rcases rows x with ⟨i,xi⟩|blank
  · obtain ⟨T,t,all⟩ := live e x i ee ex xi
    exact ⟨T,.inl t,fun _ s a _ => overlap_full sym ex t all s a⟩
  refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
  intro S s a _
  exact ⟨fun h => (polar_quiet bare (fun i xi => blank ⟨i,xi⟩) s h).elim,
    fun ⟨_,_,_,_,h⟩ => h.elim⟩

/-- The original test and the restriction to squares of unit axes
    accept exactly the same tables. -/
theorem polar_local_iff :
    ((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ↔
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :=
  ⟨fun h => polar_return_iff.mpr (polar_local h),
    fun h => polar_extend (polar_reverse h).1 (polar_reverse h).2⟩

#print axioms polar_local
#print axioms polar_extend
#print axioms polar_local_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
