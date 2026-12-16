import ReturnExcBridge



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


variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}

/-- The sole nonsilent idempotent and every compact diagonal spread
    identify exactly the same name, even on a nonseparated carrier. -/
theorem ex_truth (h : ex_joint Q e o M) (t x : X) :
    (Projective.bit Q e x ↔ x=o ∨ x=e) ∧
    (Projective.spread Q e true t t x ↔ x=e) := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,do',st,_⟩ := ir_iff.mp (ex_reconstruct h)
  have s : DistinctAxis R E := fun _ row => sep _ _ row
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dt⟩ := d.left t
  have q := (sx_table st).spine
  have eqe := ir_carry_unit p s d de dx
  have eqo : x=o ↔ u=O := by
    constructor
    · rintro rfl
      exact sep _ _ (d.same_row dx do')
    rintro rfl
    exact ((ex_projections h).2.1 x).1.mp ((d.origin dx).mpr q.origin)
  exact ⟨(ir_carry_bit p s d de dx).trans ((area_times q u u u).trans
    ((area_bit_iff q).trans (or_congr eqo.symm eqe.symm))),
    (ir_carry_spread p s d de true dt dt dx).trans
      ((dg_diagonal q (sx_table st).anchor v u).trans eqe.symm)⟩

variable {N' : Y → Y → Prop}

/-- A common nonzero truth value detects the calibration. -/
theorem ex_shared_bit (g : ex_joint Q e o M) (h : ex_joint R E O N') (d : Bridge Q R G) :
    G e E ↔ ∃ x y, G x y ∧ ¬ Origin Q x ∧ Projective.bit Q e x ∧ Projective.bit R E y := by
  have ne := ex_live_e g.1 (ex_shift_of g.2.1)
  refine ⟨fun link => ⟨e,E,link,ne,((ex_truth g e e).1.mpr (.inr rfl)),
    ((ex_truth h E E).1.mpr (.inr rfl))⟩,?_⟩
  rintro ⟨x,y,xy,n,b,c⟩
  obtain rfl := ((ex_truth g e x).1.mp b).resolve_left fun eq =>
    n (((ex_projections g).2.1 x).1.mpr eq)
  obtain rfl := ((ex_truth h E y).1.mp c).resolve_left fun eq =>
    n ((d.origin xy).mpr (((ex_projections h).2.1 y).1.mpr eq))
  exact xy

theorem ex_shared_spread (g : ex_joint Q e o M) (h : ex_joint R E O N')
    (a : X) (b : Y) :
    G e E ↔ ∃ x y, G x y ∧ Projective.spread Q e true a a x ∧
      Projective.spread R E true b b y := by
  refine ⟨fun link => ⟨e,E,link,(ex_truth g a e).2.mpr rfl,(ex_truth h b E).2.mpr rfl⟩,?_⟩
  rintro ⟨x,y,xy,l,r⟩
  obtain rfl := (ex_truth g a x).2.mp l
  obtain rfl := (ex_truth h b y).2.mp r
  exact xy

/-- Preserving just multiplication already forces the same unit and
    hence all seven operations. -/
theorem ex_operations (g : ex_joint Q e o M) (h : ex_joint R E O N') (d : Bridge Q R G) :
    (G e E ↔ ir_carry G (Projective.times Q e) (Projective.times R E)) ∧
    (G e E ↔ ir_carry_ops G Q R e E) := by
  have p : DistinctAxis Q e := (ir_iff.mp (ex_reconstruct g)).1
  have s : DistinctAxis R E := (ir_iff.mp (ex_reconstruct h)).1
  have back (m : ir_carry G (Projective.times Q e) (Projective.times R E)) : G e E := by
    obtain ⟨v,ev⟩ := d.left e
    have bit := (ex_truth g e e).1.mpr (.inr rfl)
    exact (ex_shared_bit g h d).mpr ⟨e,v,ev,ex_live_e g.1 (ex_shift_of g.2.1),bit,
      (m ev ev ev).mp bit⟩
  exact ⟨⟨fun k => ir_carry_times p s d k,back⟩,
    ⟨fun k => ir_carry_operations p s d k,fun z => back z.2.2.1⟩⟩

#print axioms ex_truth
#print axioms ex_shared_bit
#print axioms ex_shared_spread
#print axioms ex_operations
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
