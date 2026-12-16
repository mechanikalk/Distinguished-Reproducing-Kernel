import ReturnHalfSpan
import ReturnHalfDecide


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

theorem hr_member (s : Start Q e f o) (hx : dy_in Q e o e x) : Adjoint Q e f x x :=
  norm_square_fixed s.1.spine (lub_cone s ((norm_test s.1.spine s.from_contact _ _).mp hx.1))

/-- If a pair survives an interval of reciprocal width m, the
    reciprocal of its nonzero gap bounds m. -/
theorem hr_distance (s : Start Q e f o) (chain : dy_chain Q e o D)
    (fx : Adjoint Q e f x x) (fy : Adjoint Q e f y y) (lt : NormLess Q e x y) :
    ∃ t, Adjoint Q e f t t ∧ ∀ i, Projective.Mark Q e i →
      ∃ a b, D a b ∧ (dy_in Q e a b x → dy_in Q e a b y → NormBelow Q e f i t) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨d,xd⟩ := g.solve p.origin fx.1 fy.1
  have od := hr_gap_pos s lt xd
  obtain ⟨t,_,_,dt,_,_⟩ := p.two_sided_inverse (norm_fixed_gap p fx fy xd).1 (lub_live s od)
  refine ⟨t,norm_square_fixed p (lub_cone s (lub_le s (lub_pos_inv s od dt))),?_⟩
  intro i mi
  obtain ⟨a,b,w,m,ab,aw,wm,_,em,im⟩ := hr_span s chain mi
  have om := norm_strict_left p s.from_contact (lub_unit_positive s) em
  have ow := lub_pos_inv s om (cx_ab s wm)
  exact ⟨a,b,ab,fun ax ay => norm_trans p s.from_contact im
    ((lub_inv_le s od ow dt wm).mp (hr_gap_le s ax ay xd aw))⟩

theorem hr_pair_bound (h : rf_law Q e o) (s : Start Q e f o) (chain : dy_chain Q e o D)
    (hx : dy_in Q e o e x) (hy : dy_in Q e o e y) (ne : y ≠ x) :
    ∃ t, Adjoint Q e f t t ∧ ∀ i, Projective.Mark Q e i →
      ∃ a b, D a b ∧ (dy_in Q e a b x → dy_in Q e a b y → NormBelow Q e f i t) := by
  have fx := hr_member s hx
  have fy := hr_member s hy
  rcases lub_cases h s fx fy with xy|yx
  · exact hr_distance s chain fx fy xy
  obtain ⟨t,ft,test⟩ := hr_distance s chain fy fx (lub_lt s yx ne)
  refine ⟨t,ft,?_⟩
  intro i mi
  obtain ⟨a,b,ab,pass⟩ := test i mi
  exact ⟨a,b,ab,fun ax ay => pass ay ax⟩

theorem hr_single_of (h : rf_law Q e o) (s : Start Q e f o)
    (nh : hr_unbounded Q e f) : hr_single Q e o := by
  intro D chain x y mx my
  have hx := mx o e chain.1
  have hy := my o e chain.1
  rcases axis_split s.1.spine (hr_member s hy).1 (hr_member s hx).1 with eq|ne
  · exact eq.symm
  obtain ⟨t,ft,test⟩ := hr_pair_bound h s chain hx hy ne
  apply False.elim
  apply nh t ft
  intro i mi
  obtain ⟨a,b,ab,pass⟩ := test i mi
  exact pass (mx a b ab) (my a b ab)

theorem hr_finite_of (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f) : hr_finite Q e o := by
  intro D chain x y mx ne
  rcases hr_decide h s y with hy|no
  · obtain ⟨t,ft,test⟩ := hr_pair_bound h s chain (mx o e chain.1) hy ne
    obtain ⟨i,mi,ti⟩ := bound t ft
    have p := s.1.spine
    obtain ⟨j,ij⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin mi.radial (adjoint_unit p).1
    obtain ⟨a,b,ab,pass⟩ := test j (mi.step ((p.incidence.projective_plus p.moves _ _ _).mpr ij))
    exact ⟨a,b,ab,fun iy => lub_absurd s (hr_raise s ij)
      (norm_trans p s.from_contact (pass (mx a b ab) iy) ti)⟩
  exact ⟨o,e,chain.1,no⟩

#print axioms hr_member
#print axioms hr_distance
#print axioms hr_pair_bound
#print axioms hr_single_of
#print axioms hr_finite_of
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
