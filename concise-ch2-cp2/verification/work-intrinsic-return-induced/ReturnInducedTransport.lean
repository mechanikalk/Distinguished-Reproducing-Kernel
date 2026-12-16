import ReturnSingleTower
import ReturnSubplaneUniversal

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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

/-- A presentation need only distinguish labels on its radial axis.
Away from that axis, representatives with identical rows are allowed. -/
theorem idc_axis (d : Bridge Q R T) (p : DistinctAxis Q e) (ee : T e E)
    (single : ∀ {x i j}, Radial Q e x → T x i → T x j → i=j) :
    DistinctAxis R E := by
  intro u v ru row
  obtain ⟨x,xu,_,rx⟩ := d.flip.ray ee ru
  obtain ⟨y,yv⟩ := d.right v
  have eq : y=x := by
    apply p rx
    intro w
    obtain ⟨z,wz⟩ := d.left w
    exact (d.edge yv wz).trans ((row z).trans (d.edge xu wz).symm)
  subst y
  exact single rx yv xu

theorem idc_across (d : Bridge Q R T) (b : Bridge Q P G) :
    Bridge R P (fun u v => ∃ x, T x u ∧ G x v) := by
  constructor
  · intro u
    obtain ⟨x,xu⟩ := d.right u
    obtain ⟨v,xv⟩ := b.left x
    exact ⟨v,x,xu,xv⟩
  · intro v
    obtain ⟨x,xv⟩ := b.right v
    obtain ⟨u,xu⟩ := d.left x
    exact ⟨u,x,xu,xv⟩
  rintro _ _ _ _ ⟨_,a,b'⟩ ⟨_,c,d'⟩
  exact (d.edge a c).symm.trans (b.edge b' d')

theorem idc_transport (h : rf_solution Q e K L) (d : Bridge Q R T)
    (ee : T e E) (p : DistinctAxis R E) (k : ir_carry T K C) (l : ir_carry T L D') :
    rf_solution R E C D' := by
  obtain ⟨_,Z,P,G,u,v,A,b,m,r,s,a,c⟩ := h
  refine ⟨p,Z,P,fun i j => ∃ x, T x i ∧ G x j,u,v,A,
    b.imp (idc_across d) (idc_across d),⟨_,ee,m⟩,r,s,?_,?_⟩
  · rintro _ _ _ _ _ _ ⟨_,x,i⟩ ⟨_,y,j⟩ ⟨_,z,t⟩
    exact (k x y z).symm.trans (a i j t)
  rintro _ _ _ _ _ _ ⟨_,x,i⟩ ⟨_,y,j⟩ ⟨_,z,t⟩
  exact (l x y z).symm.trans (c i j t)

theorem idc_input (h : rf_solution Q e K L) : Concise.ContactInput.datum Q :=
  sgl_literal.mpr (sgl_equation.mp h).1.1

theorem idc_same {P : X → X → Prop} (h : rf_solution Q e K L) (w : Equivalent Q P) :
    rf_solution P e K L := by
  have a := po_preserve w (ev_solution_iff.mp (rf_solution_iff.mp h))
  exact rf_solution_iff.mpr (ev_solution_iff.mpr a)

#print axioms idc_axis
#print axioms idc_across
#print axioms idc_transport
#print axioms idc_input
#print axioms idc_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
