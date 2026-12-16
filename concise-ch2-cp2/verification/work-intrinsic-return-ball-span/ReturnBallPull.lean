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



/-- The image is closed under the transformation v ↦ (v+3)/v
    wherever its argument is nonzero. -/
theorem bs_pull {n' : Y} (s : Start Q e f o) (t : Start R E F O)
    (a : ∀ x, ∃ y, T x y) (one : T e E)
    (add : ir_carry T (Projective.plus Q e) (Projective.plus R E))
    (mul : ir_carry T (Projective.times Q e) (Projective.times R E))
    (two : Plus R E F E E d') (three : Plus R E F d' E n')
    (nv : ¬ Origin R v') (vx : Times R E F v' x' b')
    (sum : Plus R E F v' n' b') (hit : ∃ y, T y v') : ∃ x, T x x' := by
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have j := Seed.moves q.incidence q.moves
  have plus := p.incidence.projective_plus p.moves
  have plus' := q.incidence.projective_plus q.moves
  have times := p.incidence.projective_times p.moves
  have times' := q.incidence.projective_times q.moves
  obtain ⟨v,tv⟩ := hit
  have rv' := (product_axes vx).1
  have rv := ((mul tv one tv).mpr ((times' _ _ _).mpr (q.unit_right rv'))).1
  have live : ¬ Origin Q v := by
    intro z
    have vv := (add tv tv tv).mp ((plus _ _ _).mpr (g.plus_zero rv z))
    have eq := j.cancel q.origin ((plus' _ _ _).mp vv) (j.plus_zero rv' q.origin)
    exact nv (eq.symm ▸ q.origin)
  obtain ⟨d,ee,td⟩ := gp_double s t a one add two
  obtain ⟨n,de⟩ := g.sum_exists p.origin ee.1 (adjoint_unit p).1
  obtain ⟨_,tn⟩ := a n
  have de' := (plus' _ _ _).mp ((add td one tn).mp ((plus _ _ _).mpr de))
  have tn' : T n n' := j.single q.origin de' three ▸ tn
  obtain ⟨b,vn⟩ := g.sum_exists p.origin rv de.1
  obtain ⟨_,tb⟩ := a b
  have vn' := (plus' _ _ _).mp ((add tv tn' tb).mp ((plus _ _ _).mpr vn))
  have tb' : T b b' := j.single q.origin vn' sum ▸ tb
  obtain ⟨x,_,prod,_⟩ := p.divide_left rv live vn.1
  obtain ⟨_,tx⟩ := a x
  have prod' := (times' _ _ _).mp ((mul tv tx tb').mp ((times _ _ _).mpr prod))
  exact ⟨x,q.cancel_right nv (cx_ab t prod') (cx_ab t vx) ▸ tx⟩

#print axioms bs_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
