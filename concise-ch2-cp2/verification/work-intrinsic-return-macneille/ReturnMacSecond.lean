import ReturnMacBase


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

/-- If u³ is a nonnegative scalar d, the nonnegative square root x of
    u times its adjoint also satisfies x³ = d. Multiplying the original
    equation by its adjoint shows that x³ and d have equal squares. -/
theorem mc_abs_cube (h : rf_law Q e o) (s : Start Q e f o) (sd : SquareValue Q e f d)
    (uu : Times Q e f u u y) (yu : Times Q e f y u d) :
    ∃ x a, NormBelow Q e f o x ∧ Times Q e f x x a ∧ Times Q e f a x d := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  have ru := (product_axes uu).1
  obtain ⟨v,uv⟩ := adjoint_exists p ru
  obtain ⟨j,vv⟩ := p.product uv.1 uv.1
  obtain ⟨k,jv⟩ := p.product (product_axis vv) uv.1
  have dk := (uv.product p uv uu vv).product p uv yu (ab jv)
  have jd : Times Q e f j v d := adjoint_unique p dk (norm_square_fixed p sd) ▸ jv
  obtain ⟨a,prod⟩ := p.product ru uv.1
  have sa : SquareValue Q e f a := ⟨u,v,uv,prod⟩
  obtain ⟨x,sx,xx⟩ := ge_root h s sa
  have ra := product_axis prod
  obtain ⟨z,ax⟩ := p.product ra (norm_square_fixed p sx).1
  have sz := square_product p (unit_central ab) sa sx ax
  obtain ⟨_,aa⟩ := p.product ra ra
  obtain ⟨_,cube⟩ := p.product (product_axis aa) ra
  have yj := product_rectangle p ab uu vv prod prod aa
  have dd := product_rectangle p ab yu jd yj prod cube
  have zz := product_rectangle p ab ax ax aa xx cube
  exact ⟨x,a,lub_nonneg s sx,xx,ordered_heat_root_unique p ab sz sd zz dd ▸ ax⟩

/-- The second history realizes the cube root of the doubled unit
    on the nonnegative self-adjoint line itself. -/
theorem mc_second :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ cb_target K e ∧ hr_bounded (Links K) e f ∧ hr_listed X ∧
      ∃ x a d, NormBelow (Links K) e f o x ∧ Times (Links K) e f x x a ∧
        Times (Links K) e f a x d ∧ Plus (Links K) e f e e d := by
  obtain ⟨X,K,L,e,f,o,S,hist,target,bound,listed⟩ := hr_with
  have s := hist.2.2.1
  have p := s.1.spine
  have link : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  obtain ⟨u,y,d,uu,yu,ee⟩ := (cb_image_of hist.1 link p).mp target
  have se := lub_cone s (lub_le s (lub_unit_positive s))
  have sd := square_sum p s.from_contact se se ee
  obtain ⟨x,a,ox,xx,ax⟩ := mc_abs_cube hist.2.1 s sd uu yu
  exact ⟨X,K,L,e,f,o,S,hist,target,bound,listed,x,a,d,ox,xx,ax,ee⟩

#print axioms mc_abs_cube
#print axioms mc_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
