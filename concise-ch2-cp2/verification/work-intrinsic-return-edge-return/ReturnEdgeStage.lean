import ReturnEdgeContact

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

/-- This intermediate stage has no requirement of a preserved
    transverse contact or a nonstationary displacement. -/
def er_stage (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ (∃ M, ex_shift Q e o M) ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o

theorem er_stage_of (g : lm_base Q e o) : er_stage Q e o := by
  obtain ⟨sy,z,⟨M,m⟩,turn,ax⟩ := g
  exact ⟨sy,z,⟨M,ex_shift_of m⟩,turn,ax⟩

theorem er_axes (g : er_stage Q e o) : AxisOrbit (sx_edges Q e o) e o := by
  obtain ⟨sym,zero,⟨_,step⟩,_,axis⟩ := g
  have ne := ex_live_e sym step
  have h := sx_graph sym zero ne
  apply rl_axes_from _ ((h.origin o).mp zero) (fun z => ne ((h.origin e).mpr z))
  intro a ra
  rcases axis a ((h.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym h m,ea⟩,fun b row =>
    pin b fun t => (h a t).trans ((row t).trans (h b t).symm)⟩

theorem er_distinct (g : er_stage Q e o) : DistinctAxis Q e := by
  have ax := er_axes g
  obtain ⟨sym,zero,⟨_,step⟩,_,axis⟩ := g
  have ne := ex_live_e sym step
  have h := sx_graph sym zero ne
  intro x y rx row
  rcases axis x rx with eq|⟨_,pin⟩
  · subst x
    exact ax.pin (fun z => ne ((h.origin _).mpr z))
      ((h.origin y).mp (fun t u => zero t ((row t).mp u)))
  exact pin y fun t => (row t).symm

/-- Move to the reference axis to decide whether a row is empty.
    The displacement gives a contact at the reference. -/
theorem er_split (g : er_stage Q e o) (x : X) :
    Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨sym,zero,⟨_,step⟩,turn,axis⟩ := g
  obtain ⟨a,_,d,xa,b,rb,row⟩ := turn x
  have move := (ev_bridge sym d).origin xa
  rcases axis b rb with eq|⟨⟨_,_,m,eb⟩,_⟩
  · subst b
    exact .inl (move.mpr (fun t h => zero t ((row t).mpr h)))
  exact .inr fun z => ex_live_e sym step
    ((sc_origin m eb).mpr (fun t h => move.mp z t ((row t).mp h)))

 
theorem er_resolve (g : er_stage Q e o) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  obtain ⟨_,d⟩ := g.2.2.1
  obtain ⟨x,xy⟩ := d.1.onto y
  rcases d.2.2 x y xy with xe|h
  · exact .inr (((ex_contact_of g.1 d (fun t _ => g.2.1 t)).2 _ _ xy).mp xe)
  exact .inl h

#print axioms er_stage
#print axioms er_stage_of
#print axioms er_axes
#print axioms er_distinct
#print axioms er_split
#print axioms er_resolve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
