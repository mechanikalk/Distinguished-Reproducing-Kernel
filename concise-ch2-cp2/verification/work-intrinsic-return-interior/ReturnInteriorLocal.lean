import ReturnInteriorShrink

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

/-- For a live represented b, the fixed scalar t = b/(1+b) is strictly
    below both b and the unit. Its sixth power is an emitted square,
    and the squared magnitude of that emission remains below both. -/
theorem it_factor (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (nb : ¬ Origin Q b) :
    ∃ c y m k, Radial Q e c ∧ Cube Q e c m ∧ ¬ Origin Q y ∧ Times Q e f y y m ∧
      Adjoint Q e f m m ∧ Times Q e f m m k ∧ NormLess Q e k e ∧ NormLess Q e k b := by
  have op := Seed.moves p.incidence p.moves
  have cen : NormsCentral Q e f := unit_central ab
  have rb := (norm_square_fixed p sb).1
  obtain ⟨a,eb⟩ := op.sum_exists p.origin (show Radial Q e e from .inl rfl) rb
  have sa := square_sum p anc (unit_square p) sb eb
  have na := norm_sum_live p (unit_square p) sb p.unit eb
  obtain ⟨g,rg,ng,ag,_,_⟩ := p.two_sided_inverse eb.1 na
  have sg := square_inverse p cen sa ag
  obtain ⟨t,bg⟩ := p.product rb rg
  have nt := p.product_nonzero nb ng bg
  have rt := product_axis bg
  have st := square_product p cen sb sg bg
  have gt := p.right_dist eb (p.unit_left rg) bg ag
  have tg := op.commute p.origin gt
  have te : NormBelow Q e f t e := ⟨g,sg,tg⟩
  have te' : NormLess Q e t e := ⟨(norm_test p anc _ _).mpr te,(norm_strict p tg).mpr ng⟩
  obtain ⟨_,bt⟩ := p.product rb rt
  have tu := p.left_dist gt bg bt (p.unit_right rb)
  have tb' : NormLess Q e t b :=
    ⟨(norm_test p anc _ _).mpr ⟨_,square_product p cen sb st bt,tu⟩,
      (norm_strict p tu).mpr (p.product_nonzero nb nt bt)⟩
  obtain ⟨c,tt⟩ := p.product rt rt
  obtain ⟨y,ct⟩ := p.product (product_axis tt) rt
  obtain ⟨m,yy⟩ := p.product (product_axis ct) (product_axis ct)
  obtain ⟨k,mm⟩ := p.product (product_axis yy) (product_axis yy)
  have sc := square_product p cen st st tt
  have sy := square_product p cen sc st ct
  have sm := square_product p cen sy sy yy
  have yc := norm_mul p cen sc ct (p.unit_right (product_axis tt)) te
  have yt := norm_trans p anc yc (norm_mul p cen st tt (p.unit_right rt) te)
  have my := norm_mul p cen sy yy (p.unit_right (product_axis ct)) (norm_trans p anc yt te)
  have mt := norm_trans p anc my yt
  have km := norm_mul p cen sm mm (p.unit_right (product_axis yy)) (norm_trans p anc mt te)
  have kt := norm_trans p anc km mt
  have mul := p.incidence.projective_times p.moves
  have cub : Cube Q e t y := ⟨c,(mul _ _ _).mpr tt,(mul _ _ _).mpr ct⟩
  exact ⟨c,y,m,k,product_axis tt,Range.cube_pair p ab cub cub tt yy,
    p.product_nonzero (p.product_nonzero nt nt tt) nt ct,yy,norm_square_fixed p sm,mm,
    norm_strict_right p anc kt te',norm_strict_right p anc kt tb'⟩

/-- Every neighborhood measured by a live norm already contains a
    nonzero, self-adjoint output strictly inside the unit ball. -/
theorem it_tiny (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (nb : ¬ Origin (Links K) b) :
    ∃ x d z, K x e d ∧ Adjoint (Links K) e f d d ∧ ¬ Origin (Links K) d ∧
      UnitInterior (Links K) d ∧ Projective.pairing (Links K) e d d z ∧
      NormLess (Links K) e z b := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,_,_,rc,cm,ny,yy,fm,mm,ke,kb⟩ := it_factor p anc ab sb nb
  obtain ⟨_,hit⟩ := pp_emit r rc cm
  have pair := line_pair p fm.1 fm mm
  exact ⟨_,_,_,hit,fm,p.product_nonzero ny ny yy,
    (unit_less p anc pair).mpr ⟨(norm_test p anc _ _).mp ke.1,ke.2⟩,pair,kb⟩

/-- A single local test is enough for the global growth law. Its
    radius may be any nonzero represented norm. The contraction
    factor is a square, so a root survives undoing the contraction. -/
theorem it_local (r : ReturnsAt K e f o) (sb : SquareValue (Links K) e f b)
    (nb : ¬ Origin (Links K) b)
    (test : ∀ d, Adjoint (Links K) e f d d → (∃ x, K x e d) → UnitInterior (Links K) d →
      (∃ z, Projective.pairing (Links K) e d d z ∧ NormLess (Links K) e z b) →
      ∃ s, Times (Links K) e f s s d) : cl_full K := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  obtain ⟨c,y,m,k,rc,cm,ny,yy,fm,mm,ke,kb⟩ := it_factor p anc ab sb nb
  apply it_shrink r
  rintro d fd ⟨x,xe⟩ id'
  obtain ⟨a,⟨_,_,plus⟩,ad⟩ := (ag _ _ _).mp xe
  obtain ⟨_,ac⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mp plus).1 rc
  obtain ⟨w,dm⟩ := p.product fd.1 fm.1
  have emit := pp_emit r (product_axis ac) (Range.cube_pair p ab ad cm ac dm)
  have fw := fd.product p fm dm (ab dm)
  obtain ⟨_,dd⟩ := p.product fd.1 fd.1
  obtain ⟨_,zk⟩ := p.product (product_axis dd) (product_axis mm)
  have ww := product_rectangle p ab dm dm dd mm zk
  have pair := line_pair p fw.1 fw ww
  have de := ((unit_less p anc (line_pair p fd.1 fd dd)).mp id').1
  have sk : SquareValue (Links K) e f k := ⟨m,m,fm,mm⟩
  have le := norm_mul p (unit_central ab) sk (ab zk) (p.unit_right (product_axis mm)) de
  have we := norm_strict_right p anc le ke
  have iw := (unit_less p anc pair).mpr ⟨(norm_test p anc _ _).mp we.1,we.2⟩
  obtain ⟨_,vv⟩ := test w fw emit iw ⟨_,pair,norm_strict_right p anc le kb⟩
  obtain ⟨z,rz,zy,_⟩ := p.divide_right (product_axes yy).1 ny (product_axes vv).1
  obtain ⟨_,zz⟩ := p.product rz rz
  have sq := product_rectangle p ab zz yy zy zy vv
  exact ⟨z,p.cancel_right (p.product_nonzero ny ny yy) sq dm ▸ zz⟩

#print axioms it_factor
#print axioms it_tiny
#print axioms it_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
