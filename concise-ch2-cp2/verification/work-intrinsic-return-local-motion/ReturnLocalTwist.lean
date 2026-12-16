import ReturnLocalBase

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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- Change the second argument by a symmetry. Symmetry of the resulting
    comparison is the adjoint test for that motion. -/
theorem lm_adjoint (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    (∀ x y, ProbeHit Q D x y → ProbeHit Q D y x) ↔
      ∀ x y u v, D x u → D y v → (Q x v ↔ Q u y) := by
  constructor
  · intro t x y u v xu yv
    exact (rb_hit sy d yv x).symm.trans
      ((Iff.intro (t x y) (t y x)).trans ((rb_hit sy d xu y).trans ⟨sy _ _,sy _ _⟩))
  intro t x y hit
  obtain ⟨u,xu⟩ := d.1.1 x
  obtain ⟨v,yv⟩ := d.1.1 y
  exact ⟨u,xu,sy _ _ ((t _ _ _ _ xu yv).mp ((rb_hit sy d yv x).mp hit))⟩

/-- Applying the motion to one argument a second time restores
    every comparison, before any point coordinates are available. -/
theorem lm_undo (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (ty : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x)
    (yv : D y v) (x : X) : ProbeHit Q D x v ↔ Q x y := by
  obtain ⟨u,xu⟩ := d.1.1 x
  obtain ⟨w,vw⟩ := d.1.1 v
  exact (rb_hit sy d vw x).trans (((lm_adjoint sy d).mp ty x v u w xu vw).trans
    (d.2.2 xu yv).symm)

theorem lm_iv (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D)
    (ty : ∀ x y, ProbeHit Q D x y → ProbeHit Q D y x)
    (xy : D x y) (yz : D y z) : SameRow Q z x := by
  intro w
  exact (Iff.intro (sy z w) (sy w z)).trans ((rb_hit sy d yz w).symm.trans
    ((lm_undo sy d ty xy w).trans ⟨sy _ _,sy _ _⟩))

theorem lm_twist_row (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    SameRow (ProbeHit Q D) x y ↔ SameRow Q x y := by
  constructor
  · intro r z
    obtain ⟨u,uz⟩ := d.1.2.1 z
    exact (rb_hit sy d uz x).symm.trans ((r u).trans (rb_hit sy d uz y))
  intro r z
  obtain ⟨u,zu⟩ := d.1.1 z
  exact (rb_hit sy d zu x).trans ((r u).trans (rb_hit sy d zu y).symm)

theorem lm_twist_ray (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    Radial (ProbeHit Q D) x y ↔ Radial Q x y := by
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,xz,yz⟩
    obtain ⟨u,zu⟩ := d.1.1 z
    exact ⟨u,(rb_hit sy d zu x).mp xz,(rb_hit sy d zu y).mp yz⟩
  rintro ⟨z,xz,yz⟩
  obtain ⟨u,uz⟩ := d.1.2.1 z
  exact ⟨u,⟨z,uz,xz⟩,⟨z,uz,yz⟩⟩

theorem lm_twist_pair (sy : ∀ x y, Q x y → Q y x) (d : sc_pair Q D D) :
    sc_pair (ProbeHit Q D) D D := by
  have al (k x) : Aligned (ProbeHit Q D) k x ↔ Aligned Q k x :=
    exists_congr fun _ => and_congr (lm_twist_ray sy d) (lm_twist_row sy d)
  have m : LineMotion (ProbeHit Q D) D :=
    ⟨d.1.1,d.1.2.1,fun h k => (al k _).trans ((d.1.2.2 h k).trans (al k _).symm)⟩
  refine ⟨m,m,?_⟩
  intro x y u v xu yv
  obtain ⟨w,vw⟩ := d.1.1 v
  exact (rb_hit sy d yv x).trans ((d.2.2 xu vw).trans (rb_hit sy d vw u).symm)

#print axioms lm_adjoint
#print axioms lm_undo
#print axioms lm_iv
#print axioms lm_twist_row
#print axioms lm_twist_ray
#print axioms lm_twist_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
