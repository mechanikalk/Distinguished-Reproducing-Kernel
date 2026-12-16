import ReturnSymEntry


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

/-- With M and P fixed, the two equations M + x = y and
    y + x = P determine y and x. Two is already live. -/
theorem nx_middle (p : Spine Q e f o)
    (mx : Plus Q e f m x y) (yx : Plus Q e f y x t)
    (ma : Plus Q e f m a b) (ba : Plus Q e f b a t) : x=a ∧ y=b := by
  have op := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  have rx := ((plus _ _ _).mpr mx).2.1
  have ra := ((plus _ _ _).mpr ma).2.1
  have rm := ((plus _ _ _).mpr ma).1
  have re : Radial Q e e := .inl rfl
  obtain ⟨k,ee⟩ := op.sum_exists p.origin re re
  have nk : ¬ Origin Q k := fun z => p.not_two ⟨k,z,ee⟩
  obtain ⟨u,xk⟩ := p.product rx ee.1
  obtain ⟨v,ak⟩ := p.product ra ee.1
  have xx := p.left_dist ee (p.unit_right rx) (p.unit_right rx) xk
  have aa := p.left_dist ee (p.unit_right ra) (p.unit_right ra) ak
  obtain ⟨_,mu⟩ := op.sum_exists p.origin rm xx.1
  obtain ⟨_,mv⟩ := op.sum_exists p.origin rm aa.1
  have eq := (p.plus_assoc mx xx yx mu).symm.trans (p.plus_assoc ma aa ba mv)
  have uv := op.cancel p.origin (eq ▸ mu) mv
  have xa := p.cancel_right nk (uv ▸ xk) ak
  exact ⟨xa,op.single p.origin (xa ▸ mx) ma⟩

/-- For a,b and trace c=a+b, write n=ab.
    The two signed products have midpoint 1+n and half gap c. -/
theorem nx_offsets (p : Spine Q e f o)
    (ab : Times Q e f a b d) (sum : Plus Q e f a b c) (mid : Plus Q e f e d h)
    (ea : Plus Q e f e a x) (eb : Plus Q e f e b y) (xy : Times Q e f x y t)
    (au : Plus Q e f a u e) (bv : Plus Q e f b v e) (uv : Times Q e f u v m) :
    Plus Q e f m c h ∧ Plus Q e f h c t := by
  have op := Seed.moves p.incidence p.moves
  have ra := (product_axes ab).1
  have rb := (product_axes ab).2
  have ru := (product_axes uv).1
  have rd := product_axis ab
  have rm := product_axis uv
  have re : Radial Q e e := .inl rfl
  obtain ⟨z,ub⟩ := p.product ru rb
  have dz := p.right_dist au ab ub (p.unit_left rb)
  have zm := p.left_dist bv ub uv (p.unit_right ru)
  obtain ⟨l,bm⟩ := op.sum_exists p.origin rb rm
  obtain ⟨k,du⟩ := op.sum_exists p.origin rd ru
  obtain rfl := p.plus_assoc dz zm bm du
  obtain ⟨_,al⟩ := op.sum_exists p.origin ra bm.1
  obtain rfl := p.plus_assoc au (op.commute p.origin du) mid al
  obtain ⟨_,cm⟩ := op.sum_exists p.origin sum.1 rm
  have eq := p.plus_assoc sum bm cm al
  obtain ⟨_,ec⟩ := op.sum_exists p.origin re sum.1
  have plus := gap_expand p ea eb xy sum ec ab
  obtain ⟨_,cd⟩ := op.sum_exists p.origin sum.1 rd
  obtain ⟨_,hc⟩ := op.sum_exists p.origin mid.1 sum.1
  obtain ⟨_,et⟩ := op.sum_exists p.origin re cd.1
  have eq' := (p.plus_assoc mid (op.commute p.origin cd) hc et).trans
    (p.plus_assoc ec cd plus et).symm
  exact ⟨eq ▸ op.commute p.origin cm,eq' ▸ hc⟩

#print axioms nx_middle
#print axioms nx_offsets
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
