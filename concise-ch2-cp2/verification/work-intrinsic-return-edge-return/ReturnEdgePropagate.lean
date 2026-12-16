import ReturnEdgeSingle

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

theorem er_on_line (g : er_stage Q e o) (x y : X)
    (ex : Aligned Q e x) (ey : Aligned Q e y) : Aligned Q x y := by
  rcases er_split g x with ox|nx
  · exact total_aligned_flip ⟨x,zero_axis ox,fun _ => Iff.rfl⟩
  obtain ⟨t,rt,row⟩ := ex
  have eq : x=t := er_distinct g rt (fun z => (row z).symm)
  subst t
  obtain ⟨⟨_,_,m,ex⟩,_⟩ := (g.2.2.2.2 x rt).resolve_left (fun eq => nx (eq.symm ▸ g.2.1))
  exact total_aligned_flip ((m.1.2.2 ex y).mp (total_aligned_flip ey))

/-- Put any live middle label on the reference line. -/
theorem er_turn_quiet (g : er_stage Q e o) (nf : ¬ Origin Q f) :
    ∃ D, Bridge Q Q D ∧ ∀ x u, D x u → (sx_quiet Q f x ↔ sx_quiet Q e u) := by
  obtain ⟨a,D,d,fa,ea⟩ := g.2.2.2.1 f
  have br := ev_bridge g.1 d
  have na : ¬ Origin Q a := fun z => nf ((br.origin fa).mpr z)
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (ex_live_e g.1 step)
  refine ⟨D,br,fun x u xu => ?_⟩
  have q : sx_quiet Q f x ↔ sx_quiet Q a u :=
    ⟨sn_move_quiet br fa xu,sn_move_quiet br.flip fa xu⟩
  exact q.trans ((sc_transfer s).trans ((ev_axis_quiet (er_axes g) ((s.origin _).mp g.2.1)
    ((aligned_change s _ _).mp ea) (fun t => na ((s.origin _).mpr t)) u).trans
      (sc_transfer s).symm))

/-- Once a single live middle has only one perpendicular
    direction, transitivity propagates it to every live middle. -/
theorem er_propagate (g : er_stage Q e o) (nf : ¬ Origin Q f)
    (only : ∀ z, sx_quiet Q f z → Aligned Q e z) :
    ∀ z, sx_next Q (sx_quiet Q e) z → Aligned Q e z := by
  obtain ⟨D,d,fd⟩ := er_turn_quiet g nf
  rintro z ⟨y,ny,ey,yz⟩
  obtain ⟨A,r,ay⟩ := er_turn_quiet g ny
  obtain ⟨a,ea⟩ := r.left e
  obtain ⟨b,zb⟩ := r.left z
  obtain ⟨x,xa⟩ := d.right a
  obtain ⟨w,wb⟩ := d.right b
  have fx := (fd _ _ xa).mpr ((ay _ _ ea).mp (er_reverse g ny ey))
  have fw := (fd _ _ wb).mpr ((ay _ _ zb).mp yz)
  exact four_aligned r.flip ea zb (four_aligned d xa wb
    (er_on_line g _ _ (only x fx) (only w fw)))

#print axioms er_on_line
#print axioms er_turn_quiet
#print axioms er_propagate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
