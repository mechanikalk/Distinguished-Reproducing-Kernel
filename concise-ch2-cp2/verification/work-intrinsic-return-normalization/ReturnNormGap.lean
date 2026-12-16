import ReturnNormMid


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

/-- With x=m+d and y=m-d, the reciprocal condition gives m²=1+d². -/
theorem nr_difference (p : Spine Q e f o) (ab : Abelian Q e f)
    (inv : Times Q e f x y e) (mx : Plus Q e f m d x) (ym : Plus Q e f y d m)
    (mm : Times Q e f m m a) (dd : Times Q e f d d b) :
    Plus Q e f e b a := by
  have op := Seed.moves p.incidence p.moves
  have rd := (product_axes dd).1
  obtain ⟨_,xd⟩ := p.product mx.1 rd
  obtain ⟨_,xm⟩ := p.product mx.1 ym.1
  obtain ⟨_,dm⟩ := p.product rd ym.1
  have left := p.left_dist ym inv xd xm
  have top := p.right_dist (op.commute p.origin mx) dd (ab dm) xd
  have bot := p.right_dist mx mm dm xm
  obtain ⟨_,sum⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) (product_axis dd)
  obtain ⟨_,plus⟩ := op.sum_exists p.origin sum.1 (product_axis dm)
  have eq := p.plus_assoc sum top plus left
  have ea := op.cancel p.origin (op.commute p.origin (eq ▸ plus)) (op.commute p.origin bot)
  exact ea ▸ sum

/-- For a skew reciprocal pair the norm of the half-difference
    is exactly the shifted norm measured at the midpoint. -/
theorem nr_gap (p : Spine Q e f o) (ab : Abelian Q e f)
    (inv : Times Q e f x y e) (mx : Plus Q e f m d x) (ym : Plus Q e f y d m)
    (sm : Plus Q e f m b o) (sd : Plus Q e f d c o)
    (mb : Times Q e f m b a) (dc : Times Q e f d c t) :
    Plus Q e f e a t := by
  have op := Seed.moves p.incidence p.moves
  have rd := (product_axes dc).1
  obtain ⟨_,mm⟩ := p.product ym.1 ym.1
  obtain ⟨_,dd⟩ := p.product rd rd
  have gap := nr_difference p ab inv mx ym mm dd
  have sign := p.left_dist sm mm mb (p.times_zero_right ym.1)
  have neg := p.left_dist sd dd dc (p.times_zero_right rd)
  obtain ⟨_,ea⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) (product_axis mb)
  obtain ⟨_,endSum⟩ := op.sum_exists p.origin (product_axis dd) ea.1
  have eq := p.plus_assoc (op.commute p.origin gap) ea sign endSum
  have eq' := op.cancel p.origin (eq.symm ▸ endSum) neg
  exact eq' ▸ ea

theorem nr_reciprocal (r : ReturnsAt K e f o) (hit : K x y o) (inv : Times (Links K) e f x y e)
    (mx : Plus (Links K) e f m d x) (ym : Plus (Links K) e f y d m) :
    let Q := Links K
    ∃ b c a t, Adjoint Q e f m b ∧ Plus Q e f m b o ∧
      Adjoint Q e f d c ∧ Plus Q e f d c o ∧
      Times Q e f m b a ∧ Times Q e f d c t ∧ Plus Q e f e a t ∧ ¬ Origin Q t := by
  intro Q
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨_,xi⟩ := adjoint_exists p (product_axes inv).1
  obtain ⟨_,yj⟩ := adjoint_exists p (product_axes inv).2
  have rev := (compact_link r).mpr (p.symmetric ((compact_link r).mp hit))
  obtain ⟨_,_,mb,sm,dc,sd⟩ := nr_mid_skew p xi
    (PolarThermal.polar_thermal_skew r rev (ab inv) xi) yj
    (PolarThermal.polar_thermal_skew r hit inv yj) mx ym
  obtain ⟨_,ma⟩ := p.product mb.radial mb.1
  obtain ⟨_,dt⟩ := p.product dc.radial dc.1
  have gap := nr_gap p ab inv mx ym sm sd ma dt
  exact ⟨_,_,_,_,mb,sm,dc,sd,ma,dt,gap,norm_sum_live p (unit_square p) ⟨_,_,mb,ma⟩ p.unit gap⟩

#print axioms nr_difference
#print axioms nr_gap
#print axioms nr_reciprocal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
