import ProbeRead
import ProbeLogic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

open Concise.ContactInput
variable {τ : Nat → Bool}

theorem pg_cap (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (dc : cq_cube Q e o d c) (τ : Nat → Bool) :
    cq_upper Q e o (pg_range Q e o d K L τ) c := by
  refine ⟨ro_self w (cq_pos w (trq_two w ee) dc).1,?_⟩
  rintro x ⟨j,h⟩
  exact ro_reverse w (pg_location w r ee dc h).2.1

/-- We may impose any lower bound on the index as well as a lower
    threshold on the reading. No choice of an infinite sequence is needed. -/
theorem pg_later (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (close : trq_close Q e o d K L)
    (sz : am_star Q e o z z) (zd : ro_less Q e o z d) (k : Nat) :
    ∃ j a b, k ≤ j ∧ pg_pair Q e o d K L j a b ∧ ro_less Q e o z a := by
  obtain ⟨x,y,u,v,hx,xy,h,zu,_,_⟩ := close z sz zd
  obtain ⟨i,ix⟩ := pi_index hx
  have pu := cq_pos w xy.2.1 ((trm_cell_iff w r xy.2.1).mp h).1
  obtain ⟨t,s,us⟩ := trm_cell_total w r pu
  have p : pg_pair Q e o d K L i u t := ⟨y,v,s,⟨x,ix,xy⟩,h,us⟩
  rcases Nat.lt_or_ge i k with l|l
  · obtain ⟨a,b,g⟩ := pg_total w r ee k
    exact ⟨k,a,b,Nat.le_refl _,g,ro_trans w zu (pg_strict w r ee l p g).1⟩
  exact ⟨i,u,t,l,p,zu⟩

theorem pg_low (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (close : trq_close Q e o d K L) (no : ¬ pg_hit τ) :
    pg_reach Q e o (pg_range Q e o d K L τ) d := by
  refine ⟨⟨ro_self w (trq_two w ee).1,fun x hx l => no ((pg_cross w r ee τ).mp ⟨x,hx,l⟩)⟩,?_⟩
  intro z sz zd
  obtain ⟨j,a,b,_,p,za⟩ := pg_later w r ee close sz zd 0
  exact ⟨a,⟨j,a,b,p,.inl ⟨fun yes => no (pg_found yes),am_refl⟩⟩,za⟩

theorem pg_high (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (dc : cq_cube Q e o d c)
    (close : trq_close Q e o d K L) (yes : pg_hit τ) :
    pg_reach Q e o (pg_range Q e o d K L τ) c := by
  refine ⟨pg_cap w r ee dc τ,?_⟩
  intro z sz zc
  obtain ⟨k,hit⟩ := yes
  obtain ⟨q,sq,qd,step⟩ := pc_below w ee dc sz zc
  obtain ⟨j,a,b,kj,p,qa⟩ := pg_later w r ee close sq qd k
  obtain ⟨x,h,px,xa,ab⟩ := pg_data w r ee p
  exact ⟨b,⟨j,a,b,p,.inr ⟨⟨k,kj,hit⟩,am_refl⟩⟩,
    step (cq_pos w px xa) qa (trq_under w ee (pi_orbit h) xa) ab⟩

/-- The upper endpoint is a row in both alternatives. Only its leastness
    is equivalent to double negation. Approaching it gives an actual code. -/
theorem pg_endpoint (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (dc : cq_cube Q e o d c)
    (close : trq_close Q e o d K L) (τ : Nat → Bool) :
    (cq_lub Q e o (pg_range Q e o d K L τ) c ↔ ¬ ¬ pg_hit τ) ∧
    (pg_reach Q e o (pg_range Q e o d K L τ) c ↔ pg_hit τ) :=
  pg_tip (fixed := fun x => am_star Q e o x x) (lt := ro_less Q e o)
    (S := pg_range Q e o d K L τ) (d := d) (c := c)
    (pc_two_lt w ee dc) (ro_self w (trq_two w ee).1)
    (pg_cap w r ee dc τ) (pg_cross w r ee τ) (pg_high w r ee dc close)

theorem pg_endpoints (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (close : trq_close Q e o d K L) (τ : Nat → Bool) :
    ((∃ s, cq_lub Q e o (pg_range Q e o d K L τ) s) ↔ (¬ pg_hit τ) ∨ ¬ ¬ pg_hit τ) ∧
    ((∃ s, pg_reach Q e o (pg_range Q e o d K L τ) s) ↔ (¬ pg_hit τ) ∨ pg_hit τ) := by
  have pd := trq_two w ee
  have fd := ro_self w pd.1
  obtain ⟨c,dc⟩ := cq_eval w pd
  refine pg_some_tip (fixed := fun x => am_star Q e o x x) (lt := ro_less Q e o)
    (S := pg_range Q e o d K L τ) (d := d) (c := c)
    (pc_two_lt w ee dc) fd (pg_cap w r ee dc τ) (pg_cross w r ee τ)
    (pg_high w r ee dc close) (pg_low w r ee close) ?_ ?_
  · intro s fs
    rcases ro_total w fd fs with eq|l|g
    · exact .inr (fun h => ro_strict w h eq)
    · exact .inl l
    exact .inr (ro_reverse w g)
  intro s upper n
  refine ⟨fd,?_⟩
  intro x hx dx
  apply upper.2 x hx
  rcases ro_total w fd upper.1 with eq|l|g
  · exact ro_lt_rows w dx eq am_refl
  · exact False.elim (n l)
  exact ro_trans w g dx

#print axioms pg_cap
#print axioms pg_later
#print axioms pg_low
#print axioms pg_high
#print axioms pg_endpoint
#print axioms pg_endpoints
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
