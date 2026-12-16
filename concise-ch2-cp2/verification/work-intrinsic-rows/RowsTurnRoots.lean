import RowsTurnLive

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- At the first mark the phase is the image point itself. A two-step
    chain suffices, without a global square law on the transport. -/
theorem rows_turn_at_mark_iff (law : ReturnsAt K e f o) (y : X) :
    let Q := Links K
    PhaseImage Q e y ↔
      ∃ D : X → X → Prop, Transport K D ∧ D e y ∧
        ∃ z t w, D y z ∧ IntrinsicSum Q e z o ∧
          Area Q e f e y t ∧ Area Q e f y z w ∧ Plus Q e f t w o := by
  intro Q
  obtain ⟨p,_,ab,_⟩ := geometry law
  constructor
  · intro ph
    obtain ⟨D,c,sq,ey⟩ := (central_image law.source y).mp ph
    obtain ⟨z,yz⟩ := c.1.1 y
    have ez := rows_turn_square_chain law sq ey yz
    have sc := move_scale p (central_parallel law.source c)
      (p.bridge_pin (Transport.links c.1)) ey ey
    have ar := (rows_turn_zero_iff p ab p.unit).mpr ⟨y,sc⟩
    exact ⟨D,c.1,ey,z,o,o,yz,ez,ar,(rows_turn_consecutive p ab ez y o).mp ar,
      (Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin⟩
  rintro ⟨D,tr,ey,z,t,w,yz,ez,ar,br,neg⟩
  obtain ⟨i,sc⟩ := rows_turn_reverse_line p ab p.unit ez ar br neg
  obtain rfl := p.incidence.rays.single (scaled_value p (.inl rfl) sc) (p.unit_right sc.1)
  exact rows_turn_live_phase law tr p.unit ey yz ez sc

/-- A single reversed pair starting at any live row is equivalent
    to the global existence of central roots. -/
theorem rows_turn_roots (law : ReturnsAt K e f o) :
    let Q := Links K
    CentreRoots K ↔
      ∃ D : X → X → Prop, Transport K D ∧ SquaresTo K D (HalfTurn Q) ∧
        ∃ x y z t w, ¬ Origin Q x ∧ D x y ∧ D y z ∧
          Area Q e f x y t ∧ Area Q e f y z w ∧ Plus Q e f t w o := by
  intro Q
  obtain ⟨p,_,ab,_⟩ := geometry law
  constructor
  · intro roots
    obtain ⟨c,s,_⟩ := central_opposite law.source
    obtain ⟨D,ctr,sq⟩ := roots _ c s
    obtain ⟨y,ey⟩ := ctr.1.1 e
    obtain ⟨z,yz⟩ := ctr.1.1 y
    have ez := rows_turn_square_chain law sq ey yz
    have sc := move_scale p (central_parallel law.source ctr)
      (p.bridge_pin (Transport.links ctr.1)) ey ey
    have ar := (rows_turn_zero_iff p ab p.unit).mpr ⟨y,sc⟩
    exact ⟨D,ctr.1,sq,e,y,z,o,o,p.unit,ey,yz,ar,(rows_turn_consecutive p ab ez y o).mp ar,
      (Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin⟩
  rintro ⟨D,tr,sq,x,y,z,t,w,nx,xy,yz,ar,br,neg⟩
  exact (rows_turn_one_pair law tr sq nx xy yz ar br neg).2

/-- The spatial turn itself supplies the entire test. Its signed
    area against the original row must vanish somewhere off the origin. -/
theorem rows_turn_spatial_iff (law : ReturnsAt K e f o) :
    let Q := Links K
    CentreRoots K ↔ ∃ x y, ¬ Origin Q x ∧ Cycle.Plane Q e f o x y ∧ Area Q e f x y o := by
  intro Q
  obtain ⟨p,_,ab,_⟩ := geometry law
  constructor
  · intro roots
    obtain ⟨i,j,outputs⟩ := (Cycle.roots law).mpr roots
    obtain ⟨x,y,nx,turn,sc⟩ := ray_of_outputs law outputs
    exact ⟨x,y,nx,turn,(rows_turn_zero_iff p ab nx).mpr ⟨i,sc⟩⟩
  rintro ⟨x,y,nx,turn,ar⟩
  obtain ⟨i,sc⟩ := (rows_turn_zero_iff p ab nx).mp ar
  exact (Cycle.roots law).mp ⟨i,scalar_of_ray law nx turn sc⟩

#print axioms rows_turn_at_mark_iff
#print axioms rows_turn_roots
#print axioms rows_turn_spatial_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
