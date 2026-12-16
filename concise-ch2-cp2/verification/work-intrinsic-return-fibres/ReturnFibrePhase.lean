import ReturnCalSolution
import ReturnCalModels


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

variable {s : X}

/-- Translating a non-self-adjoint pair by a fixed scalar gives
    distinct conjugates. Their ratio has unit norm. -/
theorem fr_phase (p : Spine Q e f o) (ab : Abelian Q e f)
    (at' : Adjoint Q e f a t) (ne : a≠t) (fc : Adjoint Q e f c c) :
    ∃ v, UnitFactor Q e f v ∧
      ∃ k l, Plus Q e f a c k ∧ Plus Q e f t c l ∧ Times Q e f v l k := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨k,ac⟩ := op.sum_exists p.origin at'.radial fc.1
  obtain ⟨l,tc⟩ := op.sum_exists p.origin at'.1 fc.1
  have kl := at'.add p fc ac tc
  have nk : ¬ Origin Q k := by
    intro z
    have eq : k=o := p.pin z
    subst k
    have same := adjoint_unique p kl (adjoint_zero p)
    exact ne (op.cancel p.origin (op.commute p.origin ac) (op.commute p.origin (same ▸ tc)))
  obtain ⟨v,rv,vl,_⟩ := p.divide_right tc.1 (kl.live p nk) ac.1
  obtain ⟨u,adj⟩ := adjoint_exists p rv
  obtain ⟨x,uk⟩ := p.product adj.1 ac.1
  have eq := adjoint_unique p ((kl.reverse p).product p adj (ab vl) uk) kl
  subst x
  obtain ⟨_,vu⟩ := p.product rv adj.1
  have one := p.cancel_right nk (p.associate vu uk vl) (p.unit_left ac.1)
  exact ⟨v,⟨u,adj,one ▸ vu⟩,k,l,ac,tc,vl⟩

/-- Two different translates with the same ratio would force that
    ratio to fix their nonzero difference, and hence to equal one. -/
theorem fr_phase_inj (p : Spine Q e f o)
    (at' : Adjoint Q e f a t) (ne : a≠t)
    (fc : Adjoint Q e f c c) (fd : Adjoint Q e f d d)
    (vc : ∃ k l, Plus Q e f a c k ∧ Plus Q e f t c l ∧ Times Q e f v l k)
    (vd : ∃ k l, Plus Q e f a d k ∧ Plus Q e f t d l ∧ Times Q e f v l k) :
    c=d := by
  have op := Seed.moves p.incidence p.moves
  rcases axis_split p fc.1 fd.1 with same|diff
  · exact same
  obtain ⟨k,l,ac,tc,vl⟩ := vc
  obtain ⟨m,n,ad,td,vn⟩ := vd
  obtain ⟨x,cx⟩ := op.solve p.origin fc.1 fd.1
  have nx : ¬ Origin Q x := fun z => diff ((norm_equal p cx).mpr z)
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr cx).2.1
  obtain ⟨i,kx⟩ := op.sum_exists p.origin (at'.add p fc ac tc).radial rx
  obtain ⟨j,lx⟩ := op.sum_exists p.origin tc.1 rx
  have im := p.plus_assoc ac cx kx ad
  have jn := p.plus_assoc tc cx lx td
  subst i
  subst j
  obtain ⟨y,vy⟩ := p.product (product_axes vl).1 rx
  have yx := op.cancel p.origin (p.left_dist lx vl vy vn) kx
  subst y
  have ve := p.cancel_right nx vy (p.unit_left rx)
  subst v
  have kl := p.incidence.rays.single vl (p.unit_left tc.1)
  exact (ne (op.cancel p.origin (op.commute p.origin (kl ▸ ac)) (op.commute p.origin tc))).elim

#print axioms fr_phase
#print axioms fr_phase_inj
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
