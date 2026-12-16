import ReturnEdgeDatum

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

/-- The gain of a new comparison already holds in a starting
    chart before the transported contact test is imposed. -/
theorem er_chart_fresh (s : Start Q e f o) (c : tr_chart Q e o M) :
    er_fresh Q e M := by
  obtain ⟨_,g,_⟩ := lm_start_back s
  have sy := g.1
  have zero := g.2.1
  have m := c.2.2.2.1
  obtain ⟨w,_,we⟩ := tr_calibrate zero m
  have ew := sy _ _ we
  intro x rx
  obtain ⟨y,xy⟩ := m.1.total x
  have ry := ((tr_increment c s rx y).mp xy).1
  rcases g.2.2.2.2 y ry with eq|⟨⟨_,_,d,ey⟩,_⟩
  · subst y
    refine ⟨e,w,fun _ p step => step _ _ (step _ _ p xy) m.2.1,ew,?_⟩
    intro xw
    have xe := er_project g ⟨_,rx,fun _ => Iff.rfl⟩ ⟨e,.inl rfl,fun _ => Iff.rfl⟩ xw ew
    have hit := (m.2.2.2 _ _ xy).resolve_right (fun ⟨t,_,ot⟩ => zero _ ot)
    obtain ⟨r,b,_⟩ := sx_dual s
    obtain ⟨p,anc,_⟩ := geometry r
    exact Polar.clean p anc e ((b e e).mp (xe ▸ hit))
  obtain ⟨t,wt⟩ := d.2.1.1 w
  have yt := (d.2.2 ey wt).mp ew
  refine ⟨y,t,fun _ p step => step _ _ p xy,yt,?_⟩
  intro xt
  have eq := er_project g ⟨_,rx,fun _ => Iff.rfl⟩ ⟨_,ry,fun _ => Iff.rfl⟩ xt yt
  exact tr_no_fixed c xy (fun _ => eq ▸ Iff.rfl)

#print axioms er_chart_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
