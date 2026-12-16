import ModUniform

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.Modulus
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release
open ClaudeModel.CycleForms
variable {F : Type} [Fld F]
open ClaudeModel.SixPhase
open PhaseGrowth
variable {i : Pt F}

variable {P U : Pt F → Pt F → Prop} {x y : Pt F}

theorem eval_shift (rx : Radial Q pe x) (ry : Radial Q pe y) :
    Seed.Shift Q pe x y (x.1 + -((chartInv y.1)†),𝟘) := by
  obtain ⟨a,rfl⟩ := (model_axis_iff x).mp rx
  obtain ⟨b,rfl⟩ := (model_axis_iff y).mp ry
  have p := (model_tests F).1.geometry.spine
  exact ⟨_,model_mate b,(p.incidence.projective_plus p.moves _ _ _).mpr (model_plus a _)⟩

theorem print_live (eq : Equivalent Q P) (b : Basis.Basic P pe pf i)
    (pr : Flow.Printed P pe i U) : Basis.Live P pe U := by
  obtain ⟨Y,z,next,read,out⟩ := pr
  let V : Seed.Expr → Pt F := Seed.Expr.rec (motive := fun _ => Pt F) po pe i
    (fun _ _ x y => (x.1 + -((chartInv y.1)†),𝟘))
  have valid (t : Seed.Expr) : t.Value P pe i (V t) := by
    induction t with
    | zero => exact (eq.origin po).mp (origin_iff'.mpr rfl)
    | unit => exact rfl
    | imag => exact rfl
    | shift a c ha hc =>
      have ra := (eq.radial pe _).mpr (Basis.expr_radial b ha)
      have rc := (eq.radial pe _).mpr (Basis.expr_radial b hc)
      exact ⟨_,_,ha,hc,(Flow.shift_transfer eq pe _ _ _).mp (eval_shift ra rc)⟩
  refine ⟨Y,z,next,fun y => V (read y),?_⟩
  intro j _ x
  refine (out j x).trans (exists_congr fun y => and_congr Iff.rfl ?_)
  exact ⟨Basis.expr_unique b (valid (read y)),fun e => e ▸ valid (read y)⟩

theorem script_live :
    let P := Links (Entries (compactPoint (F:=F)))
    ∀ U, Driven.Script P pe U → Basis.Live P pe U := by
  intro P U s
  obtain ⟨⟨i,j,star,edge,pr⟩,_⟩ := s
  obtain ⟨law,eq⟩ := ReflectionExamples.model_frame F
  have tests := law.source.diagonal.tests
  have twin := gap_twin (model_tests F) eq (model_twin F)
  have m := twin_mobile tests twin
  have gi := (MotionTest.generator_edge tests (x:=i)).mpr ⟨j,star,edge⟩
  have turn := (generator_iff m).mp gi
  have h := tests.1.geometry
  have b : Basis.Basic P pe pf i :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean h.spine h.anchor),turn.turn⟩
  exact print_live eq b pr

theorem repeat_datum :
    let K := Entries (compactPoint (F:=F))
    Repeat.Law K pe pf po → Common.DatumTest K pe pf po := by
  intro K p
  obtain ⟨r,h,_⟩ := (Repeat.criterion K).mp p
  have twin := gap_twin (model_tests F) (ReflectionExamples.model_frame F).2 (model_twin F)
  have report : Common.Reporting K pe po := by
    intro x
    obtain ⟨v,D,t,xv,a,U,s,rest⟩ := h x
    exact ⟨v,D,t,xv,a,U,⟨s,script_live (F:=F) U s⟩,rest⟩
  exact ⟨report,p.2.1,r.2,Common.moving_back r report twin (fun _ => Repeat.returns p)⟩

theorem model_repeat_iff (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    Repeat.Law K pe pf po ↔ Common.DatumTest K pe pf po :=
  ⟨repeat_datum (F:=F),Repeat.forget⟩

#print axioms eval_shift
#print axioms print_live
#print axioms script_live
#print axioms repeat_datum
#print axioms model_repeat_iff
end Concise.FieldModel.Modulus
