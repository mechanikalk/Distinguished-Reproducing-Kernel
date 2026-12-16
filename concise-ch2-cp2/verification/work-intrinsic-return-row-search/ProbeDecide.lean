import ProbeLimits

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

/-- Deciding whether a given row occurs at a specified stage only needs a
    finite part of the stream and comparison of two fixed rows. -/
theorem pg_stage_test (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (sz : am_star Q e o z z) (τ : Nat → Bool) (i : Nat) :
    pg_sample Q e o d K L τ i z ∨ ¬ pg_sample Q e o d K L τ i z := by
  obtain ⟨c,dc⟩ := cq_eval w (trq_two w ee)
  obtain ⟨x,h⟩ := pg_exists w r ee τ i
  have sx := ro_self w (pg_location w r ee dc h).1.1
  rcases ro_total w sx sz with eq|l|g
  · exact .inl (pg_move h eq)
  · exact .inr (fun t => ro_strict w l (pg_same w r ee h t))
  exact .inr (fun t => ro_strict w g (pg_same w r ee t h))

/-- Even if no test result is known for the future, membership of z can
    be decided after a finite prefix. Below 2 wait for the lower reading
    to pass z. From 2 up to 8 use the upper reading, even if it is latent. -/
theorem pg_window (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (close : trq_close Q e o d K L)
    (sz : am_star Q e o z z) :
    ∃ j : Nat, ∀ τ : Nat → Bool, ∀ i, pg_sample Q e o d K L τ i z → i ≤ j := by
  have pd := trq_two w ee
  obtain ⟨c,dc⟩ := cq_eval w pd
  have sc := ro_self w (cq_pos w pd dc).1
  have lower : ro_less Q e o z d ∨ ¬ ro_less Q e o z d := by
    rcases ro_total w sz (ro_self w pd.1) with eq|l|g
    · exact .inr (fun h => ro_strict w h eq)
    · exact .inl l
    exact .inr (ro_reverse w g)
  rcases lower with zd|zd
  · obtain ⟨j,a,b,_,p,za⟩ := pg_later w r ee close sz zd 0
    refine ⟨j,?_⟩
    rintro τ i ⟨u,v,t,h⟩
    rcases Nat.lt_or_ge j i with ji|le
    · exfalso
      rcases h with ⟨_,uz⟩|⟨_,vz⟩
      · exact ro_strict w (ro_trans w za (pg_strict w r ee ji p t).1) (am_rev uz)
      exact ro_strict w (ro_trans w zd (pg_bounds w r ee dc t).2.2.2.1) (am_rev vz)
    exact le
  have top : ro_less Q e o z c ∨ ¬ ro_less Q e o z c := by
    rcases ro_total w sz sc with eq|l|g
    · exact .inr (fun h => ro_strict w h eq)
    · exact .inl l
    exact .inr (ro_reverse w g)
  rcases top with zc|zc
  · obtain ⟨q,sq,qd,step⟩ := pc_below w ee dc sz zc
    obtain ⟨j,a,b,_,p,qa⟩ := pg_later w r ee close sq qd 0
    obtain ⟨x,h,px,xa,ab⟩ := pg_data w r ee p
    have zb := step (cq_pos w px xa) qa (trq_under w ee (pi_orbit h) xa) ab
    refine ⟨j,?_⟩
    rintro τ i ⟨u,v,t,h'⟩
    rcases Nat.lt_or_ge j i with ji|le
    · exfalso
      rcases h' with ⟨_,uz⟩|⟨_,vz⟩
      · exact zd (ro_lt_rows w (pg_bounds w r ee dc t).2.2.1 uz am_refl)
      exact ro_strict w (ro_trans w zb (pg_strict w r ee ji p t).2) (am_rev vz)
    exact le
  exact ⟨0,fun _ _ h => False.elim (zc (pg_location w r ee dc h).2.1)⟩

theorem pg_regular (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (close : trq_close Q e o d K L) (τ : Nat → Bool) :
    cq_regular Q e o (pg_range Q e o d K L τ) := by
  obtain ⟨c,dc⟩ := cq_eval w (trq_two w ee)
  obtain ⟨x,p⟩ := pg_exists w r ee τ 0
  refine ⟨?_,?_,?_,⟨x,0,p⟩,c,pg_cap w r ee dc τ⟩
  · rintro y ⟨i,h⟩
    exact ro_self w (pg_location w r ee dc h).1.1
  · rintro y z ⟨i,h⟩ eq
    exact ⟨i,pg_move h eq⟩
  intro z sz
  obtain ⟨j,cut⟩ := pg_window w r ee close sz
  rcases pg_finite (fun i => pg_sample Q e o d K L τ i z)
      (pg_stage_test w r ee sz τ) j with ⟨i,_,h⟩|no
  · exact .inl ⟨i,h⟩
  right
  rintro ⟨i,h⟩
  exact no ⟨i,cut τ i h,h⟩

/-- Conditional only. Decidable-set least upper bounds at this marked
    table would decide weak omniscience for every binary stream. -/
theorem pg_weak (w : rw_marked Q e o f M D P) (r : Concise.ContactInput.readings Q e K L)
    (ee : IntrinsicSum Q e e d) (close : trq_close Q e o d K L)
    (all : cq_decided Q e o) (τ : Nat → Bool) :
    (¬ pg_hit τ) ∨ ¬ ¬ pg_hit τ :=
  (pg_endpoints w r ee close τ).1.mp (all _ (pg_regular w r ee close τ))

#print axioms pg_stage_test
#print axioms pg_window
#print axioms pg_regular
#print axioms pg_weak
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
