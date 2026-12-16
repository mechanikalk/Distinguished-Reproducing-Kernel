import ReturnGeoEntry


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

theorem nr_midpoint (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ m d, Plus Q e f m d x ∧ Plus Q e f y d m := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨t,ee⟩ := op.sum_exists p.origin re re
  have nt : ¬ Origin Q t := fun z => p.not_two ⟨t,z,ee⟩
  obtain ⟨s,xy⟩ := op.sum_exists p.origin rx ry
  obtain ⟨m,rm,mt,_⟩ := p.divide_right ee.1 nt xy.1
  have mm := p.left_dist ee (p.unit_right rm) (p.unit_right rm) mt
  obtain ⟨d,md⟩ := op.solve p.origin rm rx
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr md).2.1
  obtain ⟨u,dy⟩ := op.sum_exists p.origin rd ry
  obtain ⟨v,mu⟩ := op.sum_exists p.origin rm dy.1
  have eq := p.plus_assoc md dy xy mu
  have um := op.cancel p.origin (eq ▸ mu) mm
  exact ⟨m,d,md,um ▸ op.commute p.origin dy⟩

theorem nr_mid_sum (p : Spine Q e f o) (mx : Plus Q e f m d x)
    (ym : Plus Q e f y d m) (xy : Plus Q e f x y a) : Plus Q e f m m a := by
  have op := Seed.moves p.incidence p.moves
  have rm := ym.1
  obtain ⟨_,mm⟩ := op.sum_exists p.origin rm rm
  have eq := p.plus_assoc mx (op.commute p.origin ym) xy mm
  exact eq.symm ▸ mm

theorem nr_mid_skew (p : Spine Q e f o)
    (xi : Adjoint Q e f x i) (sx : Plus Q e f x i o)
    (yj : Adjoint Q e f y j) (sy : Plus Q e f y j o)
    (mx : Plus Q e f m d x) (ym : Plus Q e f y d m) :
    ∃ b c, Adjoint Q e f m b ∧ Plus Q e f m b o ∧
      Adjoint Q e f d c ∧ Plus Q e f d c o := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,xy⟩ := op.sum_exists p.origin xi.radial yj.radial
  obtain ⟨_,ij⟩ := op.sum_exists p.origin xi.1 yj.1
  have mm := nr_mid_sum p mx ym xy
  obtain ⟨b,mb⟩ := adjoint_exists p ym.1
  obtain ⟨_,bb⟩ := op.sum_exists p.origin mb.1 mb.1
  have eq := adjoint_unique p (mb.add p mb mm bb) (xi.add p yj xy ij)
  have z := op.plus_zero (zero_axis p.origin) p.origin
  obtain ⟨a,ma⟩ := op.sum_exists p.origin ym.1 mb.1
  have aa := p.plus_medial ma ma mm (eq ▸ bb) (p.plus_medial xy ij sx sy z)
  have sm : Plus Q e f m b o := p.pin (p.double_zero ⟨_,p.origin,aa⟩) ▸ ma
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr mx).2.1
  obtain ⟨c,dc⟩ := adjoint_exists p rd
  obtain ⟨_,bc⟩ := op.sum_exists p.origin mb.1 dc.1
  have bi := adjoint_unique p (mb.add p dc mx bc) xi
  obtain ⟨_,dd⟩ := op.sum_exists p.origin rd dc.1
  have eq' := op.cancel p.origin (p.plus_medial sm dd mx (bi ▸ bc) sx) z
  exact ⟨b,c,mb,sm,dc,eq' ▸ dd⟩

#print axioms nr_midpoint
#print axioms nr_mid_sum
#print axioms nr_mid_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
