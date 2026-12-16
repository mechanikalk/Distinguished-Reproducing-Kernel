import SignedEither
import SignedScalarGrowth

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


/-- No choice of direction is needed to get an output at every cell. -/
theorem hs_either_total (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_either Q e o Z K) (x y : X) : ∃ z, K x y z := by
  obtain ⟨_,rr,move⟩ := hs_response_scale w p
  obtain ⟨u,rx,_⟩ := am_total w (am_star_axis w rr) x
  rcases h with k|l
  · obtain ⟨z,c,_⟩ := (ac_total w u y).1
    exact ⟨z,(k x y z).mpr ((hs_scaled_value w p move rx).mpr c)⟩
  obtain ⟨z,c,_⟩ := (ac_total w u y).2
  exact ⟨z,(l x y z).mpr ((hs_opposite_read w p).mp ((hs_scaled_partner w p move rx).mpr c))⟩

theorem hs_standard_direction (w : rw_marked Q e o f M D P) :
    hs_channel Q e o (rmv Q e o) L ↔
      (¬ Q e e ∧ (∀ x y z, L x y z ↔ ac_compact Q e o x y z)) ∨
      (Q e e ∧ (∀ x y z, L x y z ↔ ac_partner Q e o x y z)) := by
  have q := (rpb_realizes w).1
  have c := raq_canonical w
  refine ⟨fun h => hs_admitted_cells w q h ((rax_admission w).mpr c),?_⟩
  intro h
  apply (hs_channel_raw w q).mpr
  rcases h with ⟨off,k⟩|⟨on,l⟩
  · exact .inl ⟨off,fun x y z => (k x y z).trans (raq_compact w c).symm⟩
  exact .inr ⟨on,fun x y z => (l x y z).trans (raq_partner w c).symm⟩

theorem hs_standard_cell (w : rw_marked Q e o f M D P)
    (c : hs_channel Q e o (rmv Q e o) L) (v : L x y t) :
    ac_compact Q e o x y t ∨ ac_partner Q e o x y t := by
  rcases (hs_standard_direction w).mp c with ⟨_,k⟩|⟨_,l⟩
  · exact .inl ((k x y t).mp v)
  exact .inr ((l x y t).mp v)

/-- A single nonzero interior point distinguishes the two exact
    responses. All choices of this point and its output give the
    same decision. The origin, with its unit output, is excluded. -/
theorem hs_interior_test (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_either Q e o Z K) (d : Equivalent Q (Links K))
    (hx : rball Q e o x) (nx : ¬ SameRow Q x o) (v : K x x t) :
    (hs_channel Q e o Z K ↔ ¬ rball Q e o t) ∧
    (rax_admits Q e Z ↔ ¬ rball Q e o t) ∧
    (¬ rax_admits Q e Z ↔ rball Q e o t) := by
  rcases hs_either_cases w p h d with ⟨c,a⟩|⟨bad,L,g,r⟩
  · have g := (hs_standard_direction w).mpr (hs_admitted_cells w p c a)
    have out := (hs_diagonal_out w hx nx (hs_standard_cell w g v)).2.1
    exact ⟨⟨fun _ => out,fun _ => c⟩,⟨fun _ => out,fun _ => a⟩,
      ⟨fun na => (na a).elim,fun inside => (out inside).elim⟩⟩
  obtain ⟨u,cell,inv⟩ := (r x x t).mp v
  have inside := (hs_diagonal_out w hx nx (hs_standard_cell w g cell)).2.2 t inv
  exact ⟨⟨fun c => (bad ((hs_response_admission w p c).mp d)).elim,fun out => (out inside).elim⟩,
    ⟨fun a => (bad a).elim,fun out => (out inside).elim⟩,⟨fun _ => inside,fun _ => bad⟩⟩

/-- The test mentions neither a loop at the unit nor an input sign.
    All comparisons, including both ball tests, use the one table. -/
theorem hs_interior_face :
    hs_face K ↔ ∃ e o f M D P Z, rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_either (Links K) e o Z K ∧
      ∃ x t, rball (Links K) e o x ∧ ¬ SameRow (Links K) x o ∧
        K x x t ∧ ¬ rball (Links K) e o t := by
  constructor
  · intro h
    obtain ⟨e,o,f,M,D,P,Z,w,p,c⟩ := hs_single_channel.mp h
    have g := hs_forget_direction c
    obtain ⟨x,hx,nx⟩ := rball_nonzero w
    obtain ⟨t,v⟩ := hs_either_total w p g x x
    exact ⟨e,o,f,M,D,P,Z,w,p,g,x,t,hx,nx,v,
      (hs_interior_test w p g (fun _ _ => Iff.rfl) hx nx v).1.mp c⟩
  rintro ⟨e,o,f,M,D,P,Z,w,p,g,x,t,hx,nx,v,out⟩
  exact hs_single_channel.mpr ⟨e,o,f,M,D,P,Z,w,p,
    (hs_interior_test w p g (fun _ _ => Iff.rfl) hx nx v).1.mpr out⟩

#print axioms hs_either_total
#print axioms hs_standard_direction
#print axioms hs_standard_cell
#print axioms hs_interior_test
#print axioms hs_interior_face
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
