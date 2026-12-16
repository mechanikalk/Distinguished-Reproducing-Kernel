import ReadingEntry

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

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem trace_add (p : Spine Q e f o) (xa : HalfTrace Q e f x a)
    (yb : HalfTrace Q e f y b) (sum : Plus Q e f x y z) (vals : Plus Q e f a b c) :
    HalfTrace Q e f z c := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,_,ax,sx,aa⟩ := xa
  obtain ⟨_,_,ay,sy,bb⟩ := yb
  obtain ⟨_,dual⟩ := ops.sum_exists p.origin ax.1 ay.1
  obtain ⟨_,total⟩ := ops.sum_exists p.origin sx.1 sy.1
  exact ⟨_,_,ax.add p ay sum dual,p.plus_medial sum dual sx sy total,
    p.plus_medial vals vals aa bb total⟩

/- Writing x as its half-trace plus a skew part, the two mixed terms
   in the norm sum to zero. The remaining skew norm gives the gap. -/
theorem trace_below (p : Spine Q e f o) (ab : Abelian Q e f)
    (xa : HalfTrace Q e f x a) (ax : Adjoint Q e f x y) (xy : Times Q e f x y z) :
    ∃ t, Times Q e f a a t ∧ NormBelow Q e f t z := by
  have ops := Seed.moves p.incidence p.moves
  have ha := xa.fixed p
  obtain ⟨u,v,skew,neg,au⟩ := xa.remainder p
  obtain ⟨_,av⟩ := ops.sum_exists p.origin ha.1 skew.1
  obtain rfl := adjoint_unique p ax (ha.add p skew au av)
  obtain ⟨_,aa⟩ := p.product ha.1 ha.1
  obtain ⟨_,uv⟩ := p.product skew.radial skew.1
  obtain ⟨_,left⟩ := p.product ha.1 skew.1
  obtain ⟨_,right⟩ := p.product ha.1 skew.radial
  obtain ⟨_,ay⟩ := p.product ha.1 av.1
  obtain ⟨_,uy⟩ := p.product skew.radial av.1
  have zero := p.left_dist (ops.commute p.origin neg) left right (p.times_zero_right ha.1)
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin (product_axis aa) (product_axis uv)
  have total := p.plus_medial sum zero (p.left_dist av aa left ay)
    (ops.commute p.origin (p.left_dist av (ab right) uv uy)) (p.right_dist au ay uy xy)
  exact ⟨_,aa,_,⟨_,_,skew,uv⟩,ops.single p.origin (ops.plus_zero sum.1 p.origin) total ▸ sum⟩

theorem project_ball (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (xa : Readings.Reading A x a) (yb : Readings.Reading A y b)
    (xy : Flow.Ball Q e x y t) : Flow.Ball Q e a b t := by
  have p := h.spine
  have tx := (reading_iff h g).mp xa
  have ty := (reading_iff h g).mp yb
  rcases xy with rfl|⟨d,_,_,_,sub,⟨_,sd,dd⟩,⟨_,sw,ww⟩,sum⟩
  · exact .inl (tx.unique p ty)
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have adj {u v} (k : Projective.star Q e u v) :=
    (conjugate_iff p h.anchor).mp ((projective_star_iff p).mp k)
  have star {u v} (k : Adjoint Q e f u v) :=
    (projective_star_iff p).mpr (adjoint_conjugate p h.anchor k)
  obtain ⟨_,td⟩ := trace_exists p (adj sd).radial
  obtain ⟨_,val⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (ty.fixed p).1 (td.fixed p).1
  obtain rfl := tx.unique p (trace_add p ty td ((add _ _ _).mp sub) val)
  obtain ⟨_,sq,lower⟩ := trace_below p ab td (adj sd) (ab ((mul _ _ _).mp dd))
  have upper := norm_trans p h.anchor lower
    ⟨_,⟨_,_,(adj sw).reverse p,(mul _ _ _).mp ww⟩,(add _ _ _).mp sum⟩
  obtain ⟨_,⟨_,_,gap,prod⟩,total⟩ := upper
  exact .inr ⟨_,_,_,_,(add _ _ _).mpr val,⟨_,star (td.fixed p),(mul _ _ _).mpr sq⟩,
    ⟨_,star (gap.reverse p),(mul _ _ _).mpr prod⟩,(add _ _ _).mpr total⟩

theorem recurs_radial (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (recurs : Recurs Q e A U a) : Radial Q e a := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have me : Mark Q e e := (Mark.zero p.origin).step ((p.incidence.projective_plus p.moves
    _ _ _).mpr (ops.commute p.origin (ops.plus_zero re p.origin)))
  have pe : Flow.Positive Q e e := ⟨e,e,⟨me,p.unit⟩,⟨me,p.unit⟩,
    (p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left re)⟩
  obtain ⟨_,_,_,_,_,_,v,ball⟩ := recurs e pe e me
  rcases ball with eq|⟨_,_,_,_,sub,_⟩
  · exact eq ▸ ((reading_iff h g).mp v).fixed p |>.1
  exact sub.1

theorem real_recurs (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (recurs : Recurs Q e A U a) :
    ∃ b, Readings.Reading A b b ∧ Recurs Q e A U b := by
  obtain ⟨b,tr⟩ := trace_exists h.spine (recurs_radial h g recurs)
  refine ⟨b,(reading_self_iff h g).mpr (tr.fixed h.spine),?_⟩
  intro t pt n mn
  obtain ⟨k,x,c,mk,late,v,read,ball⟩ := recurs t pt n mn
  have fixed := (reading_self_iff h g).mpr (((reading_iff h g).mp read).fixed h.spine)
  exact ⟨k,x,c,mk,late,v,read,project_ball h ab g fixed ((reading_iff h g).mpr tr) ball⟩

#print axioms trace_add
#print axioms trace_below
#print axioms project_ball
#print axioms recurs_radial
#print axioms real_recurs

end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
