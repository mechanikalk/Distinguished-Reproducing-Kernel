import ReturnCompareRadius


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Only the upper comparisons of the points need agree with those of
    the scalar set. This also handles an empty history by adjoining zero. -/
theorem rv_sup (s : Start (Links K) e f o) (r : ReturnsAt K e f o)
    {A U : X → Prop} (pop : ∃ t, A t ∧ NormBelow (Links K) e f o t)
    (rep : ∀ {x b}, Projective.pairing (Links K) e x x b →
      (rv_top K U x ↔ lub_upper (Links K) e f A b)) :
    rv_reply K U ↔ ∃ a, lub_upper (Links K) e f A a ∧
      ∀ b, lub_upper (Links K) e f A b → NormBelow (Links K) e f a b := by
  have p := s.1.spine
  obtain ⟨t,ht,ot⟩ := pop
  have realize : ∀ {b}, lub_upper (Links K) e f A b →
      ∃ y, Projective.pairing (Links K) e y y b :=
    fun hb => rv_realize s (norm_trans p s.from_contact ot (hb.2 t ht))
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,_,xx,_⟩ := pair_value p x x
    refine ⟨a,(rep xx).mp ((hx x).mp ((rv_le r xx xx).mpr
      (norm_refl p (rv_fixed s xx).1))),?_⟩
    intro b hb
    obtain ⟨y,yy⟩ := realize hb
    exact (rv_le r xx yy).mp ((hx y).mpr ((rep yy).mpr hb))
  rintro ⟨a,ha,least⟩
  obtain ⟨x,xx⟩ := realize ha
  refine ⟨x,fun y => ?_⟩
  obtain ⟨b,_,yy,_⟩ := pair_value p y y
  apply (rv_le r xx yy).trans
  refine Iff.trans ?_ (rep yy).symm
  exact ⟨fun ab => ⟨rv_fixed s yy,fun z hz =>
    norm_trans p s.from_contact (ha.2 z hz) ab⟩,least b⟩

#print axioms rv_sup
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
