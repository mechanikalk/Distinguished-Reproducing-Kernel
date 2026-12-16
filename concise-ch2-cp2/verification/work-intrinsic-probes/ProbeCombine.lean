import ProbeLand

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {P R' S : Nat → X → Prop} {C : Nat → GaussianCode}

theorem Lands.add (h : Three Q e f i) (m : Mobile Q e f i)
    (p : Lands Q e f P) (q : Lands Q e f R') :
    Lands Q e f (fun n z => ∃ x y, P n x ∧ R' n y ∧ Plus Q e f x y z) := by
  obtain ⟨_,a,fa,ea,ga⟩ := p
  obtain ⟨_,b,fb,eb,gb⟩ := q
  obtain ⟨_,ho⟩ := m.tests.origin
  have ops := h.ground.2.moves
  obtain ⟨_,s⟩ := ops.sum_exists ho (finite_axis fa) (finite_axis fb)
  refine ⟨_,_,finite_add m fa fb s,add_end m ea eb s,?_⟩
  intro n j nj
  obtain ⟨⟨_,ux,rx⟩,vx⟩ := ga nj
  obtain ⟨⟨_,uy,ry⟩,vy⟩ := gb nj
  obtain ⟨_,t⟩ := ops.sum_exists ho rx ry
  refine ⟨⟨_,⟨_,_,ux,uy,t⟩,t.1⟩,?_⟩
  rintro _ ⟨_,_,u,v,w⟩
  exact ⟨_,_,vx _ u,vy _ v,w⟩

theorem Lands.mul (h : Three Q e f i) (m : Mobile Q e f i)
    (p : Lands Q e f P) (q : Lands Q e f R') :
    Lands Q e f (fun n z => ∃ x y, P n x ∧ R' n y ∧ Times Q e f x y z) := by
  obtain ⟨_,a,fa,ea,ga⟩ := p
  obtain ⟨_,b,fb,eb,gb⟩ := q
  obtain ⟨_,ops,r,pr,_⟩ := h.ground
  obtain ⟨_,s⟩ := ops.product_exists r pr (finite_axis fa) (finite_axis fb)
  obtain ⟨_,pa,ba⟩ := id fa
  obtain ⟨_,pb,bb⟩ := id fb
  obtain ⟨_,ab⟩ := ops.product_exists r pr (pos_axis m pa) (pos_axis m pb)
  refine ⟨_,_,⟨_,pos_mul m pa pb ab,bound_mul m ba bb s ab⟩,mul_end m ea eb fa fb s,?_⟩
  intro n j nj
  obtain ⟨⟨_,ux,rx⟩,vx⟩ := ga nj
  obtain ⟨⟨_,uy,ry⟩,vy⟩ := gb nj
  obtain ⟨_,t⟩ := ops.product_exists r pr rx ry
  refine ⟨⟨_,⟨_,_,ux,uy,t⟩,product_axis t⟩,?_⟩
  rintro _ ⟨_,_,u,v,w⟩
  exact ⟨_,_,vx _ u,vy _ v,w⟩

theorem Lands.sub (h : Three Q e f i) (m : Mobile Q e f i)
    (p : Lands Q e f P) (q : Lands Q e f R') :
    Lands Q e f (fun n z => ∃ x y, P n x ∧ R' n y ∧ Plus Q e f y z x) := by
  obtain ⟨_,ops,r,pr,_⟩ := h.ground
  obtain ⟨_,op,_⟩ := h.square
  have fe := expr_finite m (Basis.intrinsic_iff.mpr h).turning (a:=.unit) rfl
  have neg := Lands.constant m (norm_opposite_finite m fe op)
  apply Lands.map (Lands.add h m (Lands.mul h m q neg) p)
  rintro _ _ ⟨_,x,⟨y,_,py,rfl,t⟩,px,s⟩
  obtain ⟨_,ho,opp⟩ := ops.mul_neg_one r pr op t
  have rx := ((m.panel.plus_iff _ _ _).mpr s).2.1
  exact ⟨x,y,px,py,ops.regroup r pr h.no_box opp s
    (ops.commute ho (ops.plus_zero rx ho))⟩

#print axioms Lands.add
#print axioms Lands.mul
#print axioms Lands.sub
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
