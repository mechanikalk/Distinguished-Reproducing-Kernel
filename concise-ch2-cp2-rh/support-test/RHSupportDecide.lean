import RHSupportAxis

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


/-- The argument for deciding blankness only uses two kinds of
    witness. One oblique difference and the opposites of units suffice. -/
theorem support_decide (hit : ∃ i j, Q i j)
    (di : Q d i) (small : ¬ Q d d)
    (opp : ∀ e o n, Q e e → Origin Q o → ActiveLink Q o e n o → ∃ t, Q n t) :
    ∀ x, Origin Q x ∨ ¬ Origin Q x := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨k,_,kk,_⟩ := bare_unit bare hit
  obtain ⟨o,_,_,zero,_⟩ := (bare k k k).mp kk
  obtain ⟨m,km,_⟩ := projection_opposite bare zero kk
  obtain ⟨j,mj⟩ := opp k o m kk zero km
  intro x
  obtain ⟨e,ee,ex⟩ := affine_cover_all bare live zero kk mj km x
  obtain ⟨a,t,ea,at',na⟩ := support_transfer bare ret ee di small
  obtain ⟨n,en,_⟩ := projection_opposite bare zero ee
  obtain ⟨b,nb⟩ := opp e o n ee zero en
  exact support_zero bare live zero ee ea at' na ex nb en

/-- A contact for each already nonblank point on a unit axis
    suffices for an actual disjunction at every point of the state. -/
theorem support_classify (hit : ∃ i j, Q i j) (realize : ∀ e x, Q e e → Contact.A Q e x → ¬ Origin Q x → ∃ t, Q x t) :
    ∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨e,f,ee,ff,off,_⟩ := bare_unit bare hit
  obtain ⟨o,d,_,zero,l,_⟩ := (bare e f f).mp ff
  obtain ⟨nz,small⟩ := support_oblique bare live zero ee ff off l
  obtain ⟨g,gg,gd⟩ := affine_cover_difference bare zero ff l
  obtain ⟨i,di⟩ := realize g d gg gd nz
  have opp : ∀ e o n, Q e e → Origin Q o → ActiveLink Q o e n o → ∃ t, Q n t := by
    intro h b n hh z bn
    obtain ⟨j,jj,jn⟩ := affine_cover_difference bare z hh bn
    exact realize j n jj jn (fun blank => z h
      (((projection_zero bare z bn).mp blank h).mpr hh))
  obtain ⟨m,em,_⟩ := projection_opposite bare zero ee
  obtain ⟨j,mj⟩ := opp e o m ee zero em
  intro x
  rcases support_decide bare ret hit di small opp x with blank|nonzero
  · exact .inr (fun ⟨t,xt⟩ => blank t xt)
  obtain ⟨k,kk,kx⟩ := affine_cover_all bare live zero ee mj em x
  exact .inl (realize k x kk kx nonzero)

theorem support_stability (hit : ∃ i j, Q i j) :
    (∀ x, (∃ t, Q x t) ∨ ¬ ∃ t, Q x t) ↔
    (∀ x, (¬ ¬ ∃ t, Q x t) → ∃ t, Q x t) := by
  constructor
  · intro rows x nn
    exact (rows x).resolve_right nn
  intro stable
  exact support_classify bare ret hit (fun _ x _ _ nz =>
    stable x (fun no => nz (fun i xi => no ⟨i,xi⟩)))

#print axioms support_decide
#print axioms support_classify
#print axioms support_stability
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
