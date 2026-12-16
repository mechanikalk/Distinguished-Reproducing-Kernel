import ReturnContactDatum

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


namespace HistoricalGram
variable {s : Bool} {q r : X}

/-- Ordered signed Gram data on the recovered chart. D is the diagonal
product, C the off-diagonal product and r the determinant, C + r = D.
Both readings are specified only by division with denominator D.
No complementary-sum equation is included. -/
def quotient (Q : X → X → Prop) (e f : X) (s : Bool) (x y q t : X) :=
  ∃ u v a b d c r, Projective.form Q e s x x u ∧ Projective.form Q e s y y v ∧
    Projective.form Q e s x y a ∧ Projective.form Q e s y x b ∧ Times Q e f u v d ∧
    ¬ Origin Q d ∧ Times Q e f a b c ∧ Plus Q e f c r d ∧
    Times Q e f q d r ∧ Times Q e f t d c

theorem unit_sum (p : Spine Q e f o) (nd : ¬ Origin Q d)
    (td : Times Q e f t d c) (qd : Times Q e f q d r) :
    Plus Q e f c r d ↔ Plus Q e f t q e := by
  have ops := Seed.moves p.incidence p.moves
  have rd := (product_axes td).2
  refine ⟨?_,fun sum => p.right_dist sum td qd (p.unit_left rd)⟩
  intro det
  obtain ⟨z,sum⟩ := ops.sum_exists p.origin (product_axes td).1 (product_axes qd).1
  obtain ⟨w,zw⟩ := p.product sum.1 rd
  have eq := ops.single p.origin (p.right_dist sum td qd zw) det
  subst w
  exact (p.cancel_right nd zw (p.unit_left rd)) ▸ sum

theorem quotient_iff (p : Spine Q e f o) (anc : Anchor Q e) :
    quotient Q e f s x y q t ↔ Projective.metric Q e s x y q t := by
  have mul (u v z : X) : CentreMul Q e f o u v z ↔ Times Q e f u v z :=
    (centre_mul p u v z).trans (p.incidence.projective_times p.moves u v z)
  have add := (shift_add p t q e).trans (p.incidence.projective_plus p.moves t q e)
  have eq := read_gram p (sign:=s) anc
    (show Agree (Projective.form Q e s) (Projective.form Q e s) from fun _ _ _ => Iff.rfl) x y q t
  apply Iff.trans _ eq
  constructor
  · rintro ⟨u,v,a,b,d,c,r,xx,yy,xy,yx,uv,nd,ab,det,qd,td⟩
    exact ⟨u,v,a,b,d,c,xx,yy,xy,yx,(mul _ _ _).mpr uv,nd,(mul _ _ _).mpr ab,
      (mul _ _ _).mpr td,add.mpr ((unit_sum p nd td qd).mp det)⟩
  rintro ⟨u,v,a,b,d,c,xx,yy,xy,yx,uv,nd,ab,td,sum⟩
  have div := (mul _ _ _).mp td
  have axes := (p.incidence.projective_plus p.moves t q e).mpr (add.mp sum)
  obtain ⟨r,qd⟩ := p.product axes.2.1 (product_axes div).2
  exact ⟨u,v,a,b,d,c,r,xx,yy,xy,yx,(mul _ _ _).mp uv,nd,(mul _ _ _).mp ab,
    (unit_sum p nd div qd).mpr (add.mp sum),qd,div⟩

theorem incidence (p : Spine Q e f o) (nd : ¬ Origin Q d)
    (sym : Adjoint Q e f a b) (ab : Times Q e f a b c)
    (td : Times Q e f t d c) : Origin Q t ↔ Origin Q a := by
  constructor
  · intro ht
    obtain rfl := p.pin ht
    have hc := p.incidence.rays.single td (p.times_zero_left (product_axes td).2)
    rcases p.split (product_axes ab).1 with ha|na
    · exact ha
    exact (p.product_nonzero na (sym.live p na) ab (hc.symm ▸ p.origin)).elim
  intro ha
  obtain rfl := p.pin ha
  have hc := p.incidence.rays.single ab (p.times_zero_left (product_axes ab).2)
  subst c
  have eq := p.cancel_right nd td (p.times_zero_left (product_axes td).2)
  exact eq.symm ▸ p.origin

theorem fixed_ratio (p : Spine Q e f o) (comm : Abelian Q e f)
    (nd : ¬ Origin Q d) (fd : Adjoint Q e f d d) (fc : Adjoint Q e f c c)
    (td : Times Q e f t d c) : Adjoint Q e f t t := by
  obtain ⟨u,tu⟩ := adjoint_exists p (product_axes td).1
  obtain ⟨v,du⟩ := p.product (product_axes td).2 tu.1
  have eq := adjoint_unique p (tu.product p fd td du) fc
  subst v
  exact (p.cancel_right nd (comm du) td) ▸ tu

theorem complement_fixed (p : Spine Q e f o) (ft : Adjoint Q e f t t)
    (sum : Plus Q e f t q e) : Adjoint Q e f q q := by
  have ops := Seed.moves p.incidence p.moves
  have rq := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1
  obtain ⟨u,qu⟩ := adjoint_exists p rq
  obtain ⟨v,tu⟩ := ops.sum_exists p.origin ft.1 qu.1
  have eq := adjoint_unique p (ft.add p qu sum tu) (adjoint_unit p)
  subst v
  exact (ops.cancel p.origin tu sum) ▸ qu

#print axioms quotient
#print axioms unit_sum
#print axioms quotient_iff
#print axioms incidence
#print axioms fixed_ratio
#print axioms complement_fixed
end HistoricalGram
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

