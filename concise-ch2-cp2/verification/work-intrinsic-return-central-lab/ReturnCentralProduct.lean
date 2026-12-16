import ReturnCentralCross

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- The test is linear in its middle entry. -/
theorem zcn_subtract (p : Spine Q e f o) (sum : Plus Q e f j d i)
    (first : ∀ {a b r s z}, Adjoint Q e f a b → Times Q e f a i r →
      Times Q e f b i s → Times Q e f r b z → Times Q e f s a z)
    (second : ∀ {a b r s z}, Adjoint Q e f a b → Times Q e f a j r →
      Times Q e f b j s → Times Q e f r b z → Times Q e f s a z)
    (ab : Adjoint Q e f a b) (ad : Times Q e f a d x)
    (bd : Times Q e f b d y) (xb : Times Q e f x b z) : Times Q e f y a z := by
  have rj := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).1
  obtain ⟨_,aj⟩ := p.product ab.radial rj
  obtain ⟨_,bj⟩ := p.product ab.1 rj
  obtain ⟨_,ai⟩ := p.product ab.radial sum.1
  obtain ⟨_,bi⟩ := p.product ab.1 sum.1
  obtain ⟨_,ajb⟩ := p.product (product_axis aj) ab.1
  obtain ⟨_,aib⟩ := p.product (product_axis ai) ab.1
  obtain ⟨_,ya⟩ := p.product (product_axis bd) ab.radial
  have left := p.right_dist (p.left_dist sum aj ad ai) ajb xb aib
  have right := p.right_dist (p.left_dist sum bj bd bi) (second ab aj bj ajb) ya
    (first ab ai bi aib)
  exact (Seed.moves p.incidence p.moves).cancel p.origin right left ▸ ya

/-- An asymmetric reading gives a nonzero skew-adjoint difference. -/
theorem zcn_part (p : Spine Q e f o) (ij : Adjoint Q e f i j) (ne : i ≠ j) :
    ∃ d l, Plus Q e f j d i ∧ Adjoint Q e f d l ∧ Plus Q e f d l o ∧ ¬ Origin Q d := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨d,jd⟩ := ops.solve p.origin ij.1 ij.radial
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr jd).2.1
  obtain ⟨l,dl⟩ := adjoint_exists p rd
  obtain ⟨_,il⟩ := ops.sum_exists p.origin ij.radial dl.1
  obtain rfl := adjoint_unique p ij ((ij.reverse p).add p dl jd il)
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin rd dl.1
  have z := ops.cancel p.origin (add_chain p jd sum il) (ops.plus_zero ij.1 p.origin)
  refine ⟨_,_,jd,dl,z ▸ sum,?_⟩
  intro hd
  obtain rfl := p.pin hd
  exact ne (ops.single p.origin jd (ops.plus_zero ij.1 p.origin))

/-- A skew-adjoint middle entry passing the test commutes with
every skew-adjoint k. Their product is self-adjoint and commutes
with every self-adjoint scalar. -/
theorem zcn_fixed_product (p : Spine Q e f o)
    (test : ∀ {a b r s z}, Adjoint Q e f a b → Times Q e f a i r →
      Times Q e f b i s → Times Q e f r b z → Times Q e f s a z)
    (ij : Adjoint Q e f i j) (zj : Plus Q e f i j o)
    (kl : Adjoint Q e f k l) (zero : Plus Q e f k l o)
    (ki : Times Q e f k i y) :
    Times Q e f i k y ∧ Adjoint Q e f y y ∧
      ∀ {h}, Adjoint Q e f h h → CommutesAt Q e f h y := by
  have ik := zcn_cross p test (adjoint_unit p) kl zero (p.unit_left ij.radial) ki
    (p.unit_right (product_axis ki))
  obtain ⟨_,il⟩ := p.product ij.radial kl.1
  obtain ⟨_,jl⟩ := p.product ij.1 kl.1
  have ops := Seed.moves p.incidence p.moves
  have eq := ops.cancel p.origin (p.right_dist zj il jl (p.times_zero_left kl.1))
    (ops.commute p.origin (p.left_dist zero ik il (p.times_zero_right ij.radial)))
  refine ⟨ik,kl.product p ij ki (eq ▸ jl),?_⟩
  intro h hh
  obtain ⟨_,hi⟩ := p.product hh.1 ij.radial
  obtain ⟨_,yh⟩ := p.product (product_axis ki) hh.1
  exact ⟨_,commute_reassociate p hi ik (zcn_cross p test hh kl zero hi ki yh),yh⟩
#print axioms zcn_subtract
#print axioms zcn_part
#print axioms zcn_fixed_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

