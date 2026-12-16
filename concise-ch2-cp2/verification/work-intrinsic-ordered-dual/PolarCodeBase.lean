import RowsEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw Rows
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

/-- A scalar names exactly one axial label. The witness occurs
    under an existential, never as a projection into the carrier. -/
def polar_code_carrier (Q : X → X → Prop) (e : X) :=
  {A : X → Prop // ∃ x, Radial Q e x ∧ A x ∧ ∀ y, A y → y=x}

variable {A B C T U V : polar_code_carrier Q e}

def polar_code_of (x : X) (rx : Radial Q e x) : polar_code_carrier Q e :=
  ⟨fun t => t=x,x,rx,rfl,fun _ h => h⟩

def polar_code_eq (A B : polar_code_carrier Q e) := ∃ x, A.val x ∧ B.val x

theorem polar_code_unique (ax : A.val x) (ay : A.val y) : x=y := by
  obtain ⟨_,_,_,only⟩ := A.property
  exact (only _ ax).trans (only _ ay).symm

theorem polar_code_radial (ax : A.val x) : Radial Q e x := by
  obtain ⟨_,r,_,only⟩ := A.property
  exact (only _ ax).symm ▸ r

theorem polar_code_iff (ax : A.val x) (byy : B.val y) :
    polar_code_eq A B ↔ x=y := by
  constructor
  · rintro ⟨_,u,v⟩
    exact (polar_code_unique ax u).trans (polar_code_unique v byy)
  rintro rfl
  exact ⟨_,ax,byy⟩

theorem polar_code_ext :
    polar_code_eq A B ↔ ∀ x, A.val x ↔ B.val x := by
  constructor
  · rintro ⟨x,ax,bx⟩ y
    exact ⟨fun ay => polar_code_unique ax ay ▸ bx,fun byy => polar_code_unique bx byy ▸ ax⟩
  intro same
  obtain ⟨x,_,ax,_⟩ := A.property
  exact ⟨x,ax,(same x).mp ax⟩

theorem polar_code_equivalence (Q : X → X → Prop) (e : X) :
    Equivalence (polar_code_eq (Q:=Q) (e:=e)) := by
  constructor
  · exact fun _ => polar_code_ext.mpr (fun _ => Iff.rfl)
  · exact fun h => polar_code_ext.mpr (fun x => (polar_code_ext.mp h x).symm)
  exact fun h k => polar_code_ext.mpr (fun x => (polar_code_ext.mp h x).trans (polar_code_ext.mp k x))

theorem polar_code_dec (p : Spine Q e f o) (A B : polar_code_carrier Q e) :
    polar_code_eq A B ∨ ¬polar_code_eq A B := by
  obtain ⟨_,rx,ax,_⟩ := A.property
  obtain ⟨_,ry,byy,_⟩ := B.property
  have eq := polar_code_iff ax byy
  exact (axis_split p rx ry).imp eq.mpr (fun ne h => ne (eq.mp h))

/-- Compose with any code-valued map by sending only the predicate
    through it. This operation computes a new predicate directly. -/
def polar_code_bind (A : polar_code_carrier Q e) (g : X → polar_code_carrier Q e) : polar_code_carrier Q e :=
  ⟨fun y => ∃ x, A.val x ∧ (g x).val y,by
    obtain ⟨x,_,ax,only⟩ := A.property
    obtain ⟨y,ry,gy,one⟩ := (g x).property
    refine ⟨y,ry,⟨x,ax,gy⟩,?_⟩
    rintro t ⟨z,az,gt⟩
    exact one t (only z az ▸ gt)⟩

theorem polar_code_bind_read (ax : A.val x) (g : X → polar_code_carrier Q e) :
    (polar_code_bind A g).val y ↔ (g x).val y := by
  refine ⟨?_,fun gy => ⟨x,ax,gy⟩⟩
  rintro ⟨z,az,gt⟩
  exact polar_code_unique az ax ▸ gt

#print axioms polar_code_carrier
#print axioms polar_code_of
#print axioms polar_code_eq
#print axioms polar_code_unique
#print axioms polar_code_radial
#print axioms polar_code_iff
#print axioms polar_code_ext
#print axioms polar_code_equivalence
#print axioms polar_code_dec
#print axioms polar_code_bind
#print axioms polar_code_bind_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
