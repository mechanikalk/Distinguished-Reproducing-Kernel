import ReturnHalfBase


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

open Concise.FieldModel Concise.ClaudeModel Concise.ClaudeModel.Fld

theorem hr_listing_of (l : Listing X) : hr_listed X :=
  ⟨l.decode,fun x => ⟨l.encode x,l.back x⟩⟩

/-- A self-adjoint scalar in the complexified plane is real. A
    square residual to a natural number on the real line supplies
    exactly the norm comparison to the corresponding unit mark. -/
theorem hr_field {F₀ : Type} [Fld F₀] (fix : ∀ x : F₀, x†=x)
    (bound : ∀ x : F₀, ∃ n, Mesh.Square (Mesh.count F₀ n + -x)) :
    letI := Cplx.field fix
    ∀ {P : Pt (Cplx F₀) → Pt (Cplx F₀) → Prop}, Equivalent Concise.ClaudeModel.Q P →
      hr_bounded P pe pf := by
  letI := Cplx.field fix
  intro P eq x adj
  have d := model_tests (Cplx F₀)
  have fx := (gap_adjoint d eq _ _).mpr adj
  obtain ⟨⟨a,b⟩,rfl⟩ := (model_axis_iff x).mp fx.radial
  have fixed := (model_adjoint_iff _ _).mp fx
  have nb : b = -b := congrArg Cplx.im (congrArg Prod.fst fixed)
  have z : b+b = 𝟘 := (congrArg (fun t => b+t) nb).trans (addN b)
  have bz := (Cplx.sum_zero fix b b (by rw [← mulD,z,mul_zero])).1
  subst b
  obtain ⟨n,t,slack⟩ := bound a
  have real : (Cplx.ofReal t)† = Cplx.ofReal t := Cplx.ext rfl neg_zero
  have star := (gap_adjoint d eq _ _).mp (model_adjoint (Cplx.ofReal t))
  rw [real] at star
  have add := Mesh.draw_plus fix a (t*t) P eq
  have value : a + t*t = Mesh.count F₀ n := by
    rw [slack,add_left_comm,addN,add0]
  rw [value] at add
  exact ⟨_,Mesh.mark_count fix eq n,_,⟨_,_,star,Mesh.stream_times fix t t P eq⟩,add⟩

#print axioms hr_listing_of
#print axioms hr_field
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
