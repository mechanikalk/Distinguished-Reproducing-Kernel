import SignedRayContact
import SignedFrameShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Keep the common direction, motions and comparison test. There
    is no incidence at the proposed mark or prescribed separation. -/
def hs_ray_frame (Q : X → X → Prop) (e o f : X) (R N : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ hs_perp_motion Q R ∧ R f e ∧
  Slide Q f N ∧ N o e ∧
  (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
  (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧ hs_interchange Q e

/-- Test the cover once at f. In the first case it exhibits a
    contact. In the second case every aligned contact is excluded. -/
theorem hs_ray_cases (frame : hs_ray_frame Q e o f R N) :
    ((∃ k, Aligned Q e k ∧ Q k e) ∧ ¬ Aligned Q e f) ∨
      (Aligned Q e f ∧ ∀ x y, Aligned Q x y → ¬ Q x y) := by
  obtain ⟨sym,zero,rot,fe,_,_,cover,turn,test⟩ := frame
  rcases cover f with ⟨t,ft,hit⟩|ef
  · obtain ⟨k,ek,ek'⟩ := hs_ray_bridge rot.1 fe (rw_align ft) hit
    have ke := sym _ _ ek'
    exact .inl ⟨⟨k,ek,ke⟩,hs_ray_separate zero rot fe test ek ke⟩
  refine .inr ⟨ef,?_⟩
  intro x y al hit
  obtain ⟨k,ek,ke⟩ := hs_ray_locate sym zero rot fe cover turn test al hit
  exact hs_ray_separate zero rot fe test ek ke ef

/-- This conversion uses the actual disjunction at f. It does not
    extract an arbitrary witness from a negated universal statement. -/
theorem hs_ray_contact (frame : hs_ray_frame Q e o f R N) :
    (¬ ∀ x y, Aligned Q x y → ¬ Q x y) ↔ ∃ k, Aligned Q e k ∧ Q k e := by
  constructor
  · intro some
    exact ((hs_ray_cases frame).resolve_right (fun h => some h.2)).1
  rintro ⟨k,ek,ke⟩ empty
  exact empty k e (total_aligned_flip ek) ke

theorem hs_ray_transverse (frame : hs_ray_frame Q e o f R N) :
    (¬ ∀ x y, Aligned Q x y → ¬ Q x y) ↔ ¬ Aligned Q e f := by
  constructor
  · intro some
    exact ((hs_ray_cases frame).resolve_right (fun h => some h.2)).2
  intro off
  exact (hs_ray_contact frame).mpr ((hs_ray_cases frame).resolve_right (fun h => off h.1)).1

/-- Rebuild the unscaled grid at the original point. In the marked
    frame construction only the contact k was needed to do this. -/
theorem hs_ray_grid (frame : hs_ray_frame Q e o f R N)
    (some : ¬ ∀ x y, Aligned Q x y → ¬ Q x y) : ∃ M P, il_raw Q e o f M P := by
  obtain ⟨k,ek,ke⟩ := (hs_ray_contact frame).mp some
  obtain ⟨sym,zero,rot,fe,slide,oe,cover,turn,test⟩ := frame
  have quiet : sx_quiet Q e f := fun t et => hs_perp_line rot fe (rw_align et)
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z k (sym _ _ ke)
  have off := hs_ray_outside rot test ke
  have roots : ∀ a, Aligned Q e a → Origin Q a ∨
      ∃ H J i, pmv_pair Q H J ∧ H e i ∧ H i a := by
    intro a al
    rcases hs_orbit_roots sym zero off test a al with blank|⟨H,J,i,h,ei,ia⟩
    · exact .inl blank
    exact .inr ⟨H,J,i,pmv_of h,ei,ia⟩
  have axes : ∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a :=
    fun al => hs_orbit_axes zero test al
  obtain ⟨M,m,me,step⟩ := hs_rebuild_step sym rot fe zero slide oe axes off cover turn ek ke
  have phase := hs_phase_forced sym rot fe zero slide oe axes off ek ke cover turn roots
  obtain ⟨P,grid⟩ := hs_pencil_grid sym rot fe zero slide oe off phase roots
  exact ⟨M,P,sym,m,me,quiet,nf,step,grid⟩

#print axioms hs_ray_frame
#print axioms hs_ray_cases
#print axioms hs_ray_contact
#print axioms hs_ray_transverse
#print axioms hs_ray_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
