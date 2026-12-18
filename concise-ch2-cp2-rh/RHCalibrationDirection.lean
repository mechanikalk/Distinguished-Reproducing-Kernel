import RHFrameDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k x : X}

/-- Agreement at x detects every distinction visible in any direction. -/
def CalFull (E : X → X → X → Prop) (x : X) :=
  ∀ u v, E x u v → ∀ k, E k u v

/-- Recover the axis using only inclusion between agreement relations. -/
def CalAxis (E : X → X → X → Prop) (k x : X) :=
  CalFull E x ∨ ∀ u v, E k u v → E x u v

theorem calibration_full (w : rw_marked Q e o f M D P) :
    CalFull (Contact.Agree Q) x ↔ Origin Q x := by
  constructor
  · intro full t xt
    have nx : ¬ Origin Q x := fun z => z t xt
    obtain ⟨l,nl,_,quiet⟩ := af_partner w nx
    have zero := ra_origin w
    have agree : Same Q x o l := fun a ra =>
      ⟨fun oa => (zero a oa).elim,fun la => (quiet a ra la).elim⟩
    have row := (Contact.whole Q o l).mpr (full o l ((frame_directional w.1).mpr agree))
    exact nl fun a la => zero a ((row a).mpr la)
  intro zero u v h
  exact (Contact.whole Q u v).mp (fun t => h t (.inr fun ⟨a,xa,_⟩ => zero a xa))

theorem calibration_axis (w : rw_marked Q e o f M D P) :
    CalAxis (Contact.Agree Q) k x ↔ Contact.A Q k x := by
  constructor
  · rintro (full|incl)
    · exact .inr fun ⟨t,_,xt⟩ => (calibration_full w).mp full t xt
    rcases ag_classify w k with blank|⟨a,ka⟩
    · exact .inr fun ⟨t,kt,_⟩ => blank t kt
    have nk : ¬ Origin Q k := fun z => z a ka
    obtain ⟨l,nl,_,kl⟩ := af_partner w nk
    have zero := ra_origin w
    have agree : Same Q k o l := fun t rt =>
      ⟨fun ot => (zero t ot).elim,fun lt => (kl t rt lt).elim⟩
    have xl : Same Q x o l :=
      (frame_directional w.1).mp (incl o l ((frame_directional w.1).mpr agree))
    have quiet : sx_quiet Q x l := fun t rt lt => zero t ((xl t rt).mpr lt)
    exact frame_direction.mpr (af_shorten w nk nl (af_back w nl kl) (af_back w nl quiet))
  intro axis
  rcases ag_classify w x with blank|⟨a,xa⟩
  · exact .inl ((calibration_full w).mpr blank)
  right
  intro u v h
  rcases ag_classify w k with blank|⟨b,kb⟩
  · exact (calibration_full w).mpr blank u v h x
  have nx : ¬ Origin Q x := fun z => z a xa
  have nk : ¬ Origin Q k := fun z => z b kb
  exact (frame_directional w.1).mpr
    ((af_change w nk nx (frame_direction.mp axis) u v).mpr ((frame_directional w.1).mp h))

#print axioms CalFull
#print axioms CalAxis
#print axioms calibration_full
#print axioms calibration_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
