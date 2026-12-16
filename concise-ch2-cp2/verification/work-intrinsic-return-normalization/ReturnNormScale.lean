import ReturnNormGap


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

/-- A represented magnitude has a unique oriented quotient.
    The same square computation works in both directions. -/
theorem nr_square (p : Spine Q e f o) (ab : Abelian Q e f)
    (dc : Adjoint Q e f d c) (dt : Times Q e f d c t)
    (sb : SquareValue Q e f b) (ib : Times Q e f i b d)
    (ph : AxialPhase Q e f o i) : Times Q e f b b t := by
  obtain ⟨j,ij,unit,_⟩ := ph
  have fix := norm_square_fixed p sb
  obtain ⟨_,bj⟩ := p.product fix.1 ij.1
  obtain rfl := adjoint_unique p (ij.product p fix ib bj) dc
  obtain ⟨_,bb⟩ := p.product fix.1 fix.1
  have eq := p.incidence.rays.single (square_combine p (fun _ _ _ z => ab z)
    fix unit bb ib bj (p.unit_left (product_axis bb))) dt
  exact eq ▸ bb

theorem nr_quotient (p : Spine Q e f o) (ab : Abelian Q e f)
    (dc : Adjoint Q e f d c) (sd : Plus Q e f d c o) (dt : Times Q e f d c t)
    (nt : ¬ Origin Q t) (sb : SquareValue Q e f b) (bb : Times Q e f b b t) :
    ∃ i, AxialPhase Q e f o i ∧ Times Q e f i b d := by
  have op := Seed.moves p.incidence p.moves
  have nb := Temperature.live_right p bb nt
  have fix := norm_square_fixed p sb
  obtain ⟨i,ri,ib,_⟩ := p.divide_right fix.1 nb dc.radial
  obtain ⟨j,ij⟩ := adjoint_exists p ri
  obtain ⟨_,bj⟩ := p.product fix.1 ij.1
  obtain rfl := adjoint_unique p (ij.product p fix ib bj) dc
  obtain ⟨_,mul⟩ := p.product ri ij.1
  obtain ⟨_,prod⟩ := p.product (product_axis mul) (product_axis bb)
  have eq := p.incidence.rays.single (square_combine p (fun _ _ _ z => ab z)
    fix mul bb ib bj prod) dt
  have unit := p.cancel_right nt (eq ▸ prod) (p.unit_left (product_axis bb))
  obtain ⟨_,sum⟩ := op.sum_exists p.origin ri ij.1
  obtain ⟨_,times⟩ := p.product sum.1 fix.1
  have zero := op.single p.origin (p.right_dist sum ib (ab bj) times) sd
  have skew := p.cancel_right nb (zero ▸ times) (p.times_zero_left fix.1)
  exact ⟨i,⟨j,ij,unit ▸ mul,skew ▸ sum⟩,ib⟩

theorem nr_unique (p : Spine Q e f o) (ab : Abelian Q e f)
    (dc : Adjoint Q e f d c) (dt : Times Q e f d c t) (nt : ¬ Origin Q t)
    (si : AxialPhase Q e f o i) (sb : SquareValue Q e f b) (ib : Times Q e f i b d)
    (sj : AxialPhase Q e f o j) (sa : SquareValue Q e f a) (ja : Times Q e f j a d) :
    j=i ∧ a=b := by
  have bb := nr_square p ab dc dt sb ib si
  have aa := nr_square p ab dc dt sa ja sj
  obtain rfl := ordered_heat_root_unique p ab sa sb aa bb
  exact ⟨p.cancel_right (Temperature.live_right p bb nt) ja ib,rfl⟩

#print axioms nr_square
#print axioms nr_quotient
#print axioms nr_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
