import NativeRayBridge
import NativeRayVertex
import NativeRaySide

/-! Reading displacements, side quadrance and directional spread from a single unmarked comparison table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

def TableRay (L : X → X → X → Prop) (x y s t : X) :=
  ∃ e, TableOne L e ∧ RayReading (Detected L) e x y s t

def TableSide (L : X → X → X → Prop) (x y q : X) :=
  ∃ e, TableOne L e ∧ SideQuadrance (Detected L) e x y q

def TableVertex (L : X → X → X → Prop) (x y z s t : X) :=
  ∃ e, TableOne L e ∧ VertexReading (Detected L) e x y z s t

theorem ray_equivalent {R : X → X → Prop} (g : Equivalent Q R) (e x y s t : X) :
    RayReading Q e x y s t ↔ RayReading R e x y s t :=
  exists_congr fun a => exists_congr fun b => exists_congr fun j => exists_congr fun l =>
  exists_congr fun d => exists_congr fun h =>
    and_congr (g.pairing e x x a) (and_congr (g.pairing e y y b)
      (and_congr (g.pairing e x y j) (and_congr (g.pairing e y x l)
        (and_congr (g.times e a b d) (and_congr (not_congr (g.origin d))
          (and_congr (g.times e j l h) (and_congr (g.times e t d h) (g.plus e t s e))))))))

variable (d : DualTests Q e f o) (m : PencilMeasure Q e f o L)
include d m

theorem table_read_unit (F : X → Prop) : (∃ b, TableOne L b ∧ F b) ↔ F e := by
  have one := (pencil_detect d m).unit
  refine ⟨?_,fun h => ⟨_,(one e).mpr rfl,h⟩⟩
  rintro ⟨b,h,r⟩
  exact (one b).mp h ▸ r

theorem table_ray (x y s t : X) : TableRay L x y s t ↔ RayReading Q e x y s t :=
  (table_read_unit d m (fun b => RayReading (Detected L) b x y s t)).trans
    (ray_equivalent (pencil_detect d m).contact e x y s t)

theorem table_side (x y q : X) : TableSide L x y q ↔ SideQuadrance Q e x y q := by
  have g := (pencil_detect d m).contact
  apply (table_read_unit d m (fun b => SideQuadrance (Detected L) b x y q)).trans
  exact exists_congr fun u => and_congr (g.sum x u y) (g.pairing e u u q)

theorem table_vertex (x y z s t : X) : TableVertex L x y z s t ↔ VertexReading Q e x y z s t := by
  have g := (pencil_detect d m).contact
  apply (table_read_unit d m (fun b => VertexReading (Detected L) b x y z s t)).trans
  exact exists_congr fun u => exists_congr fun v => and_congr (g.sum x u y)
    (and_congr (g.sum x v z) (ray_equivalent g e u v s t))

#print axioms TableRay
#print axioms TableSide
#print axioms TableVertex
#print axioms ray_equivalent
#print axioms table_read_unit
#print axioms table_ray
#print axioms table_side
#print axioms table_vertex
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
