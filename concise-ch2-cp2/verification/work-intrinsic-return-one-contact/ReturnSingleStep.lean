import ReturnSingleAxis
import ReturnContactLabSplit

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
/-- A test on just one displacement. Every destination is detected
on one of the two directions, except for a calibrated axial source. -/
def sgl_step (Q : X → X → Prop) (e f : X) (M : X → X → Prop) :=
  ∀ x u, M x u →
    (∃ t, Radial Q e t ∧ Q u t) ∨ Q x e ∧
      ((Radial Q e x ∧ ent_same Q e e x x) ∨
        ∃ t a V, Radial Q f t ∧ Q u t ∧ Bridge Q Q V ∧ V x a ∧ Radial Q e a)

theorem sgl_project (r : sgl_axis Q e o) (xe : Q x t) (ye : Q y t)
    (rx : Radial Q e x) (ry : Radial Q e y) : SameRow Q x y := by
  have ex : Aligned Q e x := ⟨x,rx,fun _ => Iff.rfl⟩
  have ey : Aligned Q e y := ⟨y,ry,fun _ => Iff.rfl⟩
  rcases sgl_reach r x rx with rfl|⟨_,_,p,ex'⟩
  · rcases sgl_reach r y ry with rfl|⟨_,_,p,ey'⟩
    · exact fun _ => Iff.rfl
    exact ge_touch ((p.1.2.2 ey' _).mp (total_aligned_flip ex)) xe ye
  exact ge_touch (total_aligned_flip ((p.1.2.2 ex' _).mp (total_aligned_flip ey))) xe ye

theorem sgl_local (sym : ∀ x y, Q x y → Q y x)
    (m : pmx_map Q M) (oe : M o e) (q : sx_quiet Q e f)
    (r : sgl_axis Q e o) (test : sgl_step Q e f M) :
    pmx_step Q e o M ∧
    (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
    (∀ x y u v, M x u → M y v → Q x e → Q y e →
      sx_quiet Q f u → sx_quiet Q f v → SameRow Q x y) ∧
    (Origin Q o → ∀ x, M x o → ent_same Q e e x x) := by
  have step : pmx_step Q e o M :=
    ⟨m,oe,fun x u xu => (test x u xu).elim Or.inr (fun h => .inl h.1)⟩
  have part {x u} (xu : M x u) (xe : Q x e) :=
    ((test _ _ xu).resolve_left (fun ⟨t,rt,ut⟩ =>
      ((pmx_contact sym step q).2 _ _ xu).mp xe t rt ut)).2
  have axis {x u} (xu : M x u) (xe : Q x e) (fu : sx_quiet Q f u) :=
    (part xu xe).resolve_right (fun ⟨t,_,_,rt,ut,_⟩ => fu t rt ut)
  refine ⟨step,?_,?_,?_⟩
  · intro x xe
    obtain ⟨u,xu⟩ := m.1 x
    rcases part xu xe with ⟨rx,_⟩|⟨_,a,V,_,_,v,xa,ra⟩
    · exact ⟨x,Eq,⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
        by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩,rfl,x,rx,fun _ => Iff.rfl⟩
    exact ⟨a,V,v,xa,a,ra,fun _ => Iff.rfl⟩
  · intro x y u v xu yv xe ye fu fv
    exact sgl_project r xe ye (axis xu xe fu).1 (axis yv ye fv).1
  intro zero x xo
  have xe := (step.2.2 _ _ xo).resolve_right (fun ⟨t,_,ot⟩ => zero t ot)
  exact (axis xo xe (fun t _ => zero t)).2

#print axioms sgl_step
#print axioms sgl_project
#print axioms sgl_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
