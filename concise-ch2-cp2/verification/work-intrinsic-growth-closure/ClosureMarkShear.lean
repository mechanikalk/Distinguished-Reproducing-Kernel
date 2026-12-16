import PairSquares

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


/-- Right multiplication on the second coordinate. -/
def cm_scale (Q : X → X → Prop) (e f d x y : X) :=
  ∃ a b c, Grid Q e f a b x ∧ Times Q e f b d c ∧ Grid Q e f a c y

theorem cm_total (p : Spine Q e f o) (rd : Radial Q e d) (x : X) :
    ∃ y, cm_scale Q e f d x y := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,bd⟩ := p.product gx.2.1 rd
  obtain ⟨_,gy⟩ := p.incidence.make p.moves gx.1 (product_axis bd)
  exact ⟨_,_,_,_,gx,bd,gy⟩

theorem cm_twin (p : Spine Q e f o) (xu : cm_scale Q e f d x u)
    (xv : cm_scale Q e f d x v) (y : X) : AlongColumn Q e u y v := by
  obtain ⟨_,_,_,gx,bd,gu⟩ := xu
  obtain ⟨_,_,_,hx,cd,gv⟩ := xv
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx hx (fun _ => Iff.rfl)
  obtain rfl := p.incidence.rays.single bd cd
  exact shear_twin p gu gv y

/-- The shear coefficient acts on the left and the change of
    coordinate acts on the right. Associativity suffices. -/
theorem cm_column (p : Spine Q e f o) (xu : cm_scale Q e f d x u)
    (yv : cm_scale Q e f d y v) (zw : cm_scale Q e f d z w)
    (col : AlongColumn Q e x y z) : AlongColumn Q e u v w := by
  obtain ⟨_,_,_,gx,bd,gu⟩ := xu
  obtain ⟨_,_,_,gy,cd,gv⟩ := yv
  obtain ⟨_,_,_,gz,nd,gw⟩ := zw
  obtain ⟨_,_,_,_,_,ka,kc,hi,lo,hz⟩ := column_axes p gx gy col
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gz hz (fun _ => Iff.rfl)
  obtain ⟨_,mul⟩ := p.product (product_axes kc).1 (product_axis cd)
  exact balance_along p gu gv gw ka mul hi (p.right_dist lo bd (p.associate kc cd mul) nd)

theorem cm_path (p : Spine Q e f o) (rd : Radial Q e d)
    (xa : cm_scale Q e f d x a) (yb : cm_scale Q e f d y b)
    (uc : cm_scale Q e f d u c) (vz : cm_scale Q e f d v z)
    (path : ShearPath Q e x y u v) : ShearPath Q e a b c z := by
  intro S h start
  let T := fun x y => ∃ i j, cm_scale Q e f d x i ∧ cm_scale Q e f d y j ∧ S i j
  have st : ShearTest Q e T := by
    constructor
    · rintro x y u step ⟨_,_,xi,yj,ij⟩
      obtain ⟨_,uk⟩ := cm_total p rd u
      exact ⟨_,_,uk,yj,h.left (cm_column p xi yj uk step) ij⟩
    · rintro x y v step ⟨_,_,xi,yj,ij⟩
      obtain ⟨_,vk⟩ := cm_total p rd v
      exact ⟨_,_,xi,vk,h.right (cm_column p yj xi vk step) ij⟩
    rintro x y ⟨_,_,xi,xj,ij⟩
    obtain ⟨_,yk⟩ := cm_total p rd y
    exact ⟨_,_,yk,yk,h.flat (h.left (cm_twin p xi xj _) ij)⟩
  obtain ⟨_,_,ui,vj,ij⟩ := path T st ⟨_,_,xa,yb,start⟩
  exact h.right (cm_twin p vj vz _) (h.left (cm_twin p ui uc _) ij)

#print axioms cm_scale
#print axioms cm_total
#print axioms cm_twin
#print axioms cm_column
#print axioms cm_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
