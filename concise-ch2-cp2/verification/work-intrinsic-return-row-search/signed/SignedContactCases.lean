import SignedCalibration
import SignedCollision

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
variable {sign : Bool} {K L : X → X → X → Prop}

variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- Zero scale gives every link. A nonzero scale different from the
    unit loses every old link. The remaining case is exact return. -/
theorem hs_contact_cases (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) :
    Equivalent Q (Links K) ∨ (∀ x y, Links K x y) ∨
      ((∃ x y, Links K x y) ∧ ∀ x y, Q x y → ¬ Links K x y) := by
  obtain ⟨r,rr,move⟩ := hs_response_scale w p
  have ra := am_star_axis w rr
  rcases ro_cases w r with ro|nz
  · refine .inr (.inl ?_)
    intro x y
    obtain ⟨_,rx,_⟩ := am_total w ra x
    exact (hs_scaled_links w p move h rr rx).mpr (.inl ro)
  rcases hs_row_cases w r e with re|ne
  · exact .inl ((hs_scale_exact w p move h rr).mpr re)
  obtain ⟨s,_,_,_,rs,_⟩ := am_inverse w ra nz
  obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  exact .inr (.inr ⟨⟨s,k,(hs_scaled_links w p move h rr rs).mpr (.inr (w.1 _ _ ke))⟩,
    fun _ _ xy old => ne (hs_scale_overlap w p move h rr nz xy old)⟩)

/-- On the same names and in the chosen incidence channel, keeping
    all old contacts while adding a new one forces every pair to link.
    The statement does not concern a larger carrier or new states. -/
theorem hs_strict_growth (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) :
    ((∀ x y, Q x y → Links K x y) ∧ (∃ x y, Links K x y ∧ ¬ Q x y)) ↔
      (∀ x y, Links K x y) := by
  constructor
  · rintro ⟨keep,x,y,new,absent⟩
    rcases hs_contact_cases w p h with d|all|⟨_,none⟩
    · exact (absent ((d x y).mpr new)).elim
    · exact all
    obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
    exact (none k e ke (keep k e ke)).elim
  intro all
  exact ⟨fun x y _ => all x y,o,e,all o e,ra_origin w e⟩

/-- An inhabited return on the same names with a blank row therefore
    needs only the forward implication for all old contacts. -/
theorem hs_preserve_contacts (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) (blank : Origin (Links K) j) :
    Equivalent Q (Links K) ↔ ∀ x y, Q x y → Links K x y := by
  refine ⟨fun d x y => (d x y).mp,?_⟩
  intro keep
  obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  exact (hs_contact_exact w p h).mpr ⟨⟨k,e,ke,keep k e ke⟩,j,e,blank e⟩

#print axioms hs_contact_cases
#print axioms hs_strict_growth
#print axioms hs_preserve_contacts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
