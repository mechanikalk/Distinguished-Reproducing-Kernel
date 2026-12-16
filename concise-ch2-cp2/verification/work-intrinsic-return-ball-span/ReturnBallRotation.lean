import ReturnBallBase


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



/-- The half-unit is the real coordinate of a phase with trace one.
    A square root supplies the remaining coordinate. -/
theorem bs_rot_unit (h : rf_law Q e o) (s : Start Q e f o) :
    ∃ c j, Adjoint Q e f c j ∧ Plus Q e f c j e ∧ Times Q e f c j e := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fe := adjoint_unit p
  have add := p.incidence.projective_plus p.moves
  obtain ⟨a,⟨r,orr,ar⟩,fa,oa,ae,_⟩ := dy_middle s (adjoint_zero p) fe (lub_unit_positive s)
  have ra : r=a := g.single p.origin (g.commute p.origin (g.plus_zero orr.2.1 p.origin)) ((add _ _ _).mp orr)
  subst r
  have half : Plus Q e f a a e := (add _ _ _).mp ar
  obtain ⟨k,aa⟩ := p.product fa.1 fa.1
  have ee := p.unit_right fe.1
  have ke := (Range.sq_order p s.from_contact (cx_ab s)
    (lub_cone s (lub_le s oa)) (unit_square p) aa ee).mpr (lub_le s ae)
  obtain ⟨l,sl,kl⟩ := ke
  obtain ⟨b,sb,bb⟩ := ge_root h s sl
  obtain ⟨i,ph⟩ := cx_phase h s
  obtain ⟨c,cart,_⟩ := cartesian_point p (cx_live p ph).1 fa (norm_square_fixed p sb)
  obtain ⟨j,adj,cj⟩ := cart.norm p (cx_ab s) ph ⟨k,l,aa,bb,kl⟩
  obtain ⟨y,ay,cy⟩ := (cx_trace p (cx_ab s) ph cart).mp adj
  exact ⟨c,j,adj,g.single p.origin ay half ▸ cy,cj⟩

/-- A phase of trace one satisfies c²+1=c and hence c³+1=0. -/
theorem bs_rot_cube (p : Spine Q e f o) (tr : Plus Q e f c j e)
    (cj : Times Q e f c j e) : ∃ q, Cube Q e c q ∧ Plus Q e f q e o := by
  have g := Seed.moves p.incidence p.moves
  have rc := (product_axes cj).1
  obtain ⟨d,cc⟩ := p.product rc rc
  have dc := p.left_dist tr cc cj (p.unit_right rc)
  obtain ⟨q,dc'⟩ := p.product (product_axis cc) rc
  have qc := p.right_dist dc dc' (p.unit_left rc) cc
  obtain ⟨z,eq⟩ := g.sum_exists p.origin (adjoint_unit p).1 (product_axis dc')
  have dz := add_chain p dc eq (g.commute p.origin qc)
  have zero := g.cancel p.origin dz (g.plus_zero (product_axis cc) p.origin)
  have mul := p.incidence.projective_times p.moves
  exact ⟨q,⟨d,(mul _ _ _).mpr cc,(mul _ _ _).mpr dc'⟩,zero ▸ g.commute p.origin eq⟩

/-- Rotation through a sixth root of unity negates the cube and
    puts its root strictly inside the trace half-plane. -/
theorem bs_rotate (h : rf_law Q e o) (s : Start Q e f o) (eb : NormLess Q e e b)
    (bw : Cube Q e b w) (neg : Plus Q e f d w o) :
    ∃ t, bs_half Q e f t ∧ Cube Q e t d := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have fb := mc_right s (adjoint_unit p) (lub_le s eb)
  obtain ⟨c,j,adj,tr,cj⟩ := bs_rot_unit h s
  obtain ⟨q,cq,qe⟩ := bs_rot_cube p tr cj
  obtain ⟨t,bc⟩ := p.product fb.1 adj.radial
  obtain ⟨u,bj⟩ := p.product fb.1 adj.1
  have test : bs_half Q e f t :=
    ⟨u,b,fb.product p adj bc (cx_ab s bj),p.left_dist tr bc bj (p.unit_right fb.1),eb⟩
  have add := p.incidence.projective_plus p.moves
  have rw' := ((add _ _ _).mpr neg).2.1
  have rq := ((add _ _ _).mpr qe).1
  obtain ⟨_,wq⟩ := p.product rw' rq
  have zw := p.left_dist qe wq (p.unit_right rw') (p.times_zero_right rw')
  have same := g.cancel p.origin (g.commute p.origin zw) (g.commute p.origin neg)
  exact ⟨t,test,Range.cube_pair p (cx_ab s) bw cq bc (same ▸ wq)⟩

#print axioms bs_rot_unit
#print axioms bs_rot_cube
#print axioms bs_rotate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
