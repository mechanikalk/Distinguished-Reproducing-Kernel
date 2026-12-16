import ReturnCubicGapRecord


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type} [Base F]

/-- Coordinates in the basis 1, r, r² with r³ = 2. -/
def cu_scalar (a : F) : F × F × F := (a,𝟘,𝟘)

def cu_plus (x y : F × F × F) : F × F × F :=
  (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)

def cu_neg (x : F × F × F) : F × F × F :=
  (-x.1, -x.2.1, -x.2.2)

def cu_mul (x y : F × F × F) : F × F × F :=
  (x.1*y.1 + ((Base.one : F)+Base.one)*(x.2.1*y.2.2+x.2.2*y.2.1),
   x.1*y.2.1 + x.2.1*y.1 + ((Base.one : F)+Base.one)*(x.2.2*y.2.2),
   x.1*y.2.2 + x.2.1*y.2.1 + x.2.2*y.1)

def cu_adj (x : F × F × F) : F × F × F :=
  (x.1*x.1 + -(((Base.one : F)+Base.one)*(x.2.1*x.2.2)),
   ((Base.one : F)+Base.one)*(x.2.2*x.2.2) + -(x.1*x.2.1),
   x.2.1*x.2.1 + -(x.1*x.2.2))

def cu_norm (x : F × F × F) : F :=
  (cu_mul x (cu_adj x)).1

def cu_inv (x : F × F × F) : F × F × F :=
  cu_mul (cu_scalar (Base.inv (cu_norm x))) (cu_adj x)

#print axioms cu_scalar
#print axioms cu_plus
#print axioms cu_neg
#print axioms cu_mul
#print axioms cu_adj
#print axioms cu_norm
#print axioms cu_inv
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
