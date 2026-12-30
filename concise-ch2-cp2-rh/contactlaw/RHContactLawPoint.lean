import RHContactLawFactor


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- Directional agreement pins down the whole row of each
    projected name. Only the comparison and a contact are used. -/
theorem contactlaw_unique (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (kt : Q k t)
    (ka : Contact.A Q k a) (kb : Contact.A Q k b)
    (ab : Contact.Agree Q k a b) : Contact.Row Q a b := by
  rcases contactlaw_fixed h kt ka with za|⟨_,_,p,pa⟩
  · intro j
    refine ⟨fun aj => (za j aj).elim,?_⟩
    intro bj
    obtain ⟨i,ki,bi⟩ := contactlaw_internal h bj kb
    exact (za i ((ab i ki).mpr bi)).elim
  obtain ⟨j,tj⟩ := p.2.1.1 t
  obtain ⟨i,ki,ai⟩ := contactlaw_internal h ((p.2.2 pa tj).mp kt) ka
  have ba := (p.1.2.2 pa b).mp (local_incidence kb)
  exact ge_touch (frame_direction.mp (local_incidence ba)) ai ((ab i ki).mp ai)

/-- The whole projection on the direction defined by (4) is
    characterized by (5). The unit is not required here. -/
theorem contactlaw_projection (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) (kt : Q k t) (x : X) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a ∧
      ∀ b, Contact.A Q k b → (Contact.Agree Q k x b ↔ Contact.Row Q a b) := by
  obtain ⟨a,_,hit,all,_⟩ := contactlaw_project h kt x
  have same := contactlaw_agree (contactlaw_symmetry h) all
  have ka : Contact.A Q k a := by
    rcases hit with z|⟨_,_,p,pa⟩
    · exact .inr (fun ⟨i,_,ai⟩ => z i ai)
    exact (p.1.2.2 pa k).mp (.inl am_refl)
  refine ⟨a,ka,same,?_⟩
  intro b kb
  exact ⟨fun xb => contactlaw_unique h kt ka kb (fun i ki => (same i ki).symm.trans (xb i ki)),
    fun row i ki => (same i ki).trans (row i)⟩

/-- Even without deciding whether k is live, agreement with k
    characterizes the full row at every point. -/
theorem contactlaw_point (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  intro k x
  refine ⟨fun row => ⟨.inl row,fun i _ => row i⟩,?_⟩
  rintro ⟨kx,same⟩ t
  constructor
  · intro xt
    obtain ⟨i,ki,xi⟩ := contactlaw_internal h xt kx
    exact (contactlaw_unique h ((same i ki).mp xi) kx (.inl am_refl) same t).mp xt
  intro kt
  exact (contactlaw_unique h kt kx (.inl am_refl) same t).mpr kt

/-- A nonempty table preserved by every simultaneous change can
    satisfy the point law and still admit no perpendicular output.
    The specified return fails already at the blank endpoint. -/
theorem contactlaw_boundary :
    ∃ (X : Type) (Q : X → X → Prop), (∃ x y, Q x y) ∧
    (∀ T : X → X, ∀ x y, Q (T x) (T y) ↔ Q x y) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ e f x u, ¬ PathTurn Q f e x u) ∧
    ¬ (∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a) := by
  refine ⟨Bool,fun _ _ => True,⟨true,true,True.intro⟩,fun _ _ _ => Iff.rfl,?_,?_,?_⟩
  · exact fun _ _ => ⟨fun row => ⟨.inl row,fun i _ => row i⟩,fun _ _ => Iff.rfl⟩
  · exact fun _ _ x _ turn => turn.1 x (.inl (fun _ => Iff.rfl)) True.intro
  intro back
  obtain ⟨_,_,_,_,_,blank,_⟩ := (back true true true true).mp True.intro
  exact blank true True.intro

#print axioms contactlaw_unique
#print axioms contactlaw_projection
#print axioms contactlaw_point
#print axioms contactlaw_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
