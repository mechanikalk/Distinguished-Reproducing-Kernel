import PositiveEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open Positive

/-- The reciprocal contact of a fixed scalar has two fixed endpoints.
    A sign on either endpoint gives a sign on the original scalar. -/
theorem script_sign_edge (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f i)
    (cover : ∀ x y, Radial Q e x → Radial Q e y → Q x y →
      (∃ U, Flow.At Q e j U x) ∨ (∃ U, Flow.At Q e j U y))
    (read : ∀ {x U}, Flow.At Q e j U x → Adjoint Q e f x x → NormSign Q e f x)
    (hx : Adjoint Q e f x x) : NormSign Q e f x := by
  rcases p.split hx.1 with zero|nx
  · exact norm_zero p zero
  obtain ⟨y,k,neg,hy,yk,edge⟩ := norm_mate p anc m hx nx
  rcases cover x k hx.1 (product_axes yk).2 edge with ⟨_,hit⟩|⟨_,hit⟩
  · exact read hit hx
  have comm : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  have ny : ¬ Origin Q y := by
    obtain ⟨_,z,add⟩ := neg
    exact fun t => nx (((norm_equal p add).mpr t).symm ▸ z)
  obtain ⟨_,adj⟩ := adjoint_exists p (product_axes yk).2
  have hk : Adjoint Q e f k k := p.cancel_right ny (hy.inverse p adj yk) (comm yk) ▸ adj
  rcases read hit hk with sk|⟨_,ka,sa⟩
  · exact .inr ⟨y,neg,square_inverse p (unit_central comm) sk (comm yk)⟩
  exact .inl (square_inverse p (unit_central comm) sa
    (Direction.opposite_product m.panel ka (sr_opp_flip m neg) (comm yk)))

/-- Both alternatives in the sign test descend along the flag projection.
    One lift of the label suffices even when the flag is not unique. -/
theorem script_sign_project (p : Spine Q e f o)
    (read : ∀ a, Adjoint (FlagPlane Q e f) (east p) (north p) a a →
      NormSign (FlagPlane Q e f) (east p) (north p) a)
    (hx : Adjoint Q e f x x) : NormSign Q e f x := by
  have l := flag_lift p
  have sq := lift_square p l (a:=east p) (b:=north p) rfl rfl
  obtain ⟨u,rfl⟩ := l.onto x
  rcases read u ((l.adjoint p rfl rfl).mpr hx) with s|⟨a,⟨b,z,neg⟩,s⟩
  · exact .inl ((sq u).mp s)
  exact .inr ⟨a.point,⟨b.point,(l.origin b).mp z,
    (l.plus p (a:=east p) (b:=north p) rfl rfl).mp neg⟩,(sq a).mp s⟩

theorem script_sign_reduction (law : Repeat.Law K e f o)
    (arrive : let p := ((Repeat.criterion K).mp law).1.spine
      let P := FlagPlane (Links K) e f
      ∀ {j x U}, Basis.Basic P (east p) (north p) j →
        Flow.Continuity P (east p) (north p) j → Flow.At P (east p) j U x →
        Adjoint P (east p) (north p) x x → NormSign P (east p) (north p) x)
    (hx : Adjoint (Links K) e f x x) : NormSign (Links K) e f x := by
  have r := ((Repeat.criterion K).mp law).1
  have d := r.source.diagonal.tests
  have ft := flag_tests d
  have m := twin_mobile ft (flag_twin d)
  obtain ⟨j,gj⟩ := flag_generator law
  obtain ⟨basic,closed⟩ := flag_graph law gj
  have g := (code_graph_iff basic).mp closed
  refine script_sign_project r.spine (fun _ fixed => ?_) hx
  exact script_sign_edge ft.1.geometry.spine ft.1.geometry.anchor m (flag_coverage law gj)
    (fun atx ax => arrive basic g atx ax) fixed

theorem script_sign_to_coverage (p : Spine Q e f o) (anc : Anchor Q e)
    (ab : Abelian Q e f) (signs : ∀ x, Adjoint Q e f x x → NormSign Q e f x) :
    UnitCoverage Q := by
  apply (unit_coverage_iff p anc ab).mpr
  apply (positive_coverage_signs p).mpr
  intro a fixed
  rcases signs a fixed with sq|⟨b,⟨_,z,neg⟩,sq⟩
  · exact .inl sq
  exact .inr ⟨b,p.pin z ▸ neg,sq⟩

#print axioms script_sign_edge
#print axioms script_sign_project
#print axioms script_sign_reduction
#print axioms script_sign_to_coverage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
