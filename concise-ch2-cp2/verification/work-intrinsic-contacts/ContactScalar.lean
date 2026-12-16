import ContactProject
import ContactEncode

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


/- Scalar words can be read using any imaginary mark. -/
noncomputable def unitExpr : Expr → Expr :=
  Expr.rec (motive := fun _ => Expr) .zero .unit .unit (fun _ _ a b => .shift a b)

theorem unit_expr_value (c : Expr) (x : X) :
    c.Value Q e e x ↔ (unitExpr c).Value Q e i x := by
  induction c generalizing x with
  | zero | unit | imag => exact Iff.rfl
  | shift a b ha hb =>
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (ha u) (and_congr (hb v) Iff.rfl)

theorem reprint (i : X) (pr : Flow.Printed Q e e V) : Flow.Printed Q e i V := by
  obtain ⟨Y,init,next,read,act⟩ := pr
  exact ⟨Y,init,next,fun y => unitExpr (read y),fun n x =>
    (act n x).trans (exists_congr fun y => and_congr Iff.rfl (unit_expr_value (read y) x))⟩

theorem scalar_recurs (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (graph : ∀ n a, V n a ↔ ∃ x, U n x ∧ Readings.Reading A x a)
    (recurs : Readings.Recurs Q e A V a) : Readings.Recurs Q e A U a := by
  intro t pt n mn
  obtain ⟨k,b,c,mk,late,v,bc,ball⟩ := recurs t pt n mn
  obtain ⟨x,ux,xb⟩ := (graph k b).mp v
  have bb := (reading_self_iff h g).mpr (((reading_iff h g).mp xb).fixed h.spine)
  obtain rfl := ((reading_iff h g).mp bc).unique h.spine ((reading_iff h g).mp bb)
  exact ⟨k,x,c,mk,late,ux,xb,ball⟩

/- On the flag plane, a scalar word remains signed rational through
   each mate and addition. -/
theorem scalar_mate (p : Spine Q e f o) (m₀ : Mobile Q e f i)
    (rx : Continuity.SignedRatio Q e x) (mate : Mate Q e x y) :
    Continuity.SignedRatio Q e y := by
  rcases mate.2.2 with zero | edge
  · exact .inl zero.2
  have nx : ¬ Origin Q x := fun z => z _ edge
  obtain ⟨_,sq⟩ := p.product mate.1 mate.1
  have ns := p.product_nonzero nx nx sq
  have ps := (sr_square m₀ rx sq).resolve_left ns
  obtain ⟨_,pi,inv⟩ := pos_div m₀ ps (pos_unit m₀)
  obtain ⟨_,neg,out⟩ := mate_factor m₀.panel ⟨x,sr_fixed m₀ rx,sq⟩ mate ns inv
  exact sr_mul m₀ (sr_neg m₀ (.inr (.inl pi)) neg) rx out

theorem scalar_signed (p : Spine Q e f o) (m₀ : Mobile Q e f i)
    (c : Expr) (val : c.Value Q e e x) : Continuity.SignedRatio Q e x := by
  induction c generalizing x with
  | zero => exact .inl val
  | unit | imag =>
    change x=e at val
    exact val.symm ▸ sr_unit m₀
  | shift a b ha hb =>
    obtain ⟨_,_,u,v,_,mate,add⟩ := val
    exact sr_add m₀ (ha u) (scalar_mate p m₀ (hb v) mate) ((m₀.panel.plus_iff _ _ _).mp add)

theorem scalar_gap (m₀ : Mobile Q e f i)
    (ra : Continuity.SignedRatio Q e a) (rb : Continuity.SignedRatio Q e b)
    (add : Plus Q e f a d b) : Continuity.SignedRatio Q e d := by
  obtain ⟨_,ho⟩ := m₀.tests.origin
  have ops := m₀.panel.moves
  obtain ⟨_,neg⟩ := ops.solve ho (sr_axis m₀ ra) (zero_axis ho)
  have z := ops.plus_zero ((m₀.panel.plus_iff _ _ _).mpr add).2.1 ho
  exact sr_add m₀ rb (sr_neg m₀ ra ⟨_,ho,neg⟩)
    (Direction.Gap.ungroup m₀.panel (ops.commute ho add) neg z)

#print axioms unitExpr
#print axioms unit_expr_value
#print axioms reprint
#print axioms scalar_recurs
#print axioms scalar_mate
#print axioms scalar_signed
#print axioms scalar_gap

/- The lift is bijective on the marked ray. Both marks and signed
   ratios can be transferred without choosing a section. -/
section
variable {π : Y → X} {ae af ao : Y}
variable (lft : Polar.Lift Q e π) (sp : Spine Q e f o)
variable (ea : π ae=e) (fb : π af=f) (oc : π ao=o)
include lft sp ea fb oc

theorem scalar_mark (x : Y) : Mark (Pull Q π) ae x ↔ Mark Q e (π x) := by
  subst e
  constructor
  · intro g
    exact g (fun y => Mark Q (π ae) (π y))
      (fun _ z => Mark.zero ((lft.origin _).mp z))
      (fun _ _ mark s => mark.step ((lft.projective_plus sp rfl fb oc).mp s))
  intro g
  refine g (fun w => ∀ y, π y=w → Mark (Pull Q π) ae y) ?_ ?_ x rfl
  · intro _ ho y eq
    exact Mark.zero ((lft.origin y).mpr (eq.symm ▸ ho))
  · intro u v prev add y eq
    obtain ⟨z,rfl⟩ := lft.onto u
    subst v
    exact (prev z rfl).step ((lft.projective_plus sp rfl fb oc).mpr add)

theorem scalar_positive (x : Y) :
    Flow.Positive (Pull Q π) ae x ↔ Flow.Positive Q e (π x) := by
  have live (d : Y) := and_congr (scalar_mark lft sp ea fb oc d) (not_congr (lft.origin d))
  exact lft.witness fun d => lft.witness fun a =>
    and_congr (live d) (and_congr (live a) (lft.projective_times sp ea fb oc))

theorem scalar_ratio (x : Y) :
    Continuity.SignedRatio (Pull Q π) ae x ↔ Continuity.SignedRatio Q e (π x) := by
  have pos := scalar_positive lft sp ea fb oc
  exact or_congr (lft.origin x) (or_congr (pos x) (lft.witness fun y =>
    and_congr (pos y) (lft.witness fun z =>
      and_congr (lft.origin z) (lft.projective_plus sp ea fb oc))))
end

/- The missing part of the scaled squared distance is signed rational
   for scalar words. Its positivity is a separate geometric assertion. -/
theorem scalar_remainder (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    {u v : Expr} (va : u.Value Q e e a) (vb : v.Value Q e e b) (mk : Mark Q e k)
    (diff : Plus Q e f b d a) (sq : Times Q e f d d t) (mult : Times Q e f t k z)
    (sum : Plus Q e f z w e) : Continuity.SignedRatio Q e w := by
  have p := h.spine
  have lft := flag_lift p
  have fp := flag_spine p
  have m₀ := (planar_iff.mp (flag_drawing p h.anchor ab).plane).mobile fp.origin
  have expr := lift_expr_iff lft p (ai:=east p) (ae:=east p) (af:=north p) (ao:=center p)
    rfl rfl rfl (.inl rfl)
  have mark := scalar_mark lft p (ae:=east p) (af:=north p) (ao:=center p) rfl rfl rfl
  have ratio := scalar_ratio lft p (ae:=east p) (af:=north p) (ao:=center p) rfl rfl rfl
  have mul {x y z : Flag Q e f} := lft.times p (a:=east p) (b:=north p)
    (x:=x) (y:=y) (z:=z) rfl rfl
  have add {x y z : Flag Q e f} := lft.plus p (a:=east p) (b:=north p)
    (x:=x) (y:=y) (z:=z) rfl rfl
  obtain ⟨a',rfl⟩ := lft.onto a
  obtain ⟨b',rfl⟩ := lft.onto b
  obtain ⟨d',rfl⟩ := lft.onto d
  obtain ⟨t',rfl⟩ := lft.onto t
  obtain ⟨k',rfl⟩ := lft.onto k
  obtain ⟨z',rfl⟩ := lft.onto z
  obtain ⟨w',rfl⟩ := lft.onto w
  have ra := scalar_signed fp m₀ u ((expr u a').mpr va)
  have rb := scalar_signed fp m₀ v ((expr v b').mpr vb)
  have rd := scalar_gap m₀ rb ra (add.mpr diff)
  have rt := sr_mul m₀ rd rd (mul.mpr sq)
  have rz := sr_mul m₀ rt (sr_mark m₀ ((mark k').mpr mk)) (mul.mpr mult)
  exact (ratio w').mp (scalar_gap m₀ rz (sr_unit m₀) (add.mpr sum))

#print axioms scalar_mark
#print axioms scalar_positive
#print axioms scalar_ratio
#print axioms scalar_remainder

theorem mark_square_value (h : FactorGeometry Q e f o) (mx : Mark Q e x) :
    SquareValue Q e f x := by
  have p := h.spine
  have se : SquareValue Q e f e := ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩
  refine mx (SquareValue Q e f) ?_ ?_
  · intro z oz
    obtain rfl := p.pin oz
    exact ⟨_,_,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩
  exact fun _ _ sa inc => square_sum p h.anchor sa se
    ((p.incidence.projective_plus p.moves _ _ _).mp inc)

theorem ratio_square_value (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (px : Flow.Positive Q e x) : SquareValue Q e f x ∧ ¬ Origin Q x := by
  have p := h.spine
  obtain ⟨_,_,den,num,m⟩ := px
  exact ⟨square_remove p (unit_central ab) (mark_square_value h den.1) den.2
    ((p.incidence.projective_times p.moves _ _ _).mp m) (mark_square_value h num.1),
    (live_factors p m num.2).2⟩

theorem live_scalar_positive (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (rx : Continuity.SignedRatio Q e x) (sx : SquareValue Q e f x) (nx : ¬ Origin Q x) :
    Flow.Positive Q e x := by
  rcases rx with z | pos | ⟨_,pos,_,zero,opp⟩
  · exact (nx z).elim
  · exact pos
  have p := h.spine
  exact (norm_sum_live p sx (ratio_square_value h ab pos).1 nx
    ((p.incidence.projective_plus p.moves _ _ _).mp opp) zero).elim

/- The strict comparison asks for a rational remainder. Projection
   can only increase it, by the norm of the omitted component times
   the mark. This proves that the signed remainder is positive. -/
theorem scalar_near (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) {u v : Expr} (va : u.Value Q e e a) (vb : v.Value Q e e b)
    (xa : Readings.Reading A x a) (yb : Readings.Reading A y b)
    (mk : Mark Q e k) (near : Flow.Near Q e x y k) : Flow.Near Q e a b k := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have tx := (reading_iff h g).mp xa
  have ty := (reading_iff h g).mp yb
  obtain ⟨d,n,w,r,diff,⟨_,star,dd⟩,nk,pr,last⟩ := near
  have ad := (conjugate_iff p h.anchor).mp ((projective_star_iff p).mp star)
  obtain ⟨_,td⟩ := trace_exists p ad.radial
  obtain ⟨_,val⟩ := ops.sum_exists p.origin (ty.fixed p).1 (td.fixed p).1
  obtain rfl := tx.unique p (trace_add p ty td ((add _ _ _).mp diff) val)
  obtain ⟨_,sq,below⟩ := trace_below p ab td ad (ab ((mul _ _ _).mp dd))
  obtain ⟨_,sk⟩ := p.product (product_axis sq) mk.radial
  obtain ⟨_,sg,gap⟩ := norm_mul p (unit_central ab) (mark_square_value h mk)
    (ab sk) (ab ((mul _ _ _).mp nk)) below
  obtain ⟨_,plus⟩ := ops.sum_exists p.origin ((add _ _ _).mpr gap).2.1 last.2.1
  have total := add_chain p gap plus ((add _ _ _).mp last)
  obtain ⟨sr,nr⟩ := ratio_square_value h ab pr
  have pos := live_scalar_positive h ab (scalar_remainder h ab va vb mk val sq sk total)
    (square_sum p h.anchor sg sr plus) (norm_sum_live p sr sg nr (ops.commute p.origin plus))
  have fixed := (projective_star_iff p).mpr (adjoint_conjugate p h.anchor (td.fixed p))
  exact ⟨_,_,_,_,(add _ _ _).mpr val,⟨_,fixed,(mul _ _ _).mpr sq⟩,(mul _ _ _).mpr sk,
    pos,(add _ _ _).mpr total⟩

theorem scalar_fast (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (pr : Flow.Printed Q e e V)
    (graph : ∀ n a, V n a ↔ ∃ x, U n x ∧ Readings.Reading A x a)
    (speed : Flow.FastGraph Q e U) : Flow.FastGraph Q e V := by
  obtain ⟨_,_,_,_,act⟩ := pr
  intro n r s mn mr ms nr ns a b va vb k step
  obtain ⟨_,_,eva⟩ := (act r a).mp va
  obtain ⟨_,_,evb⟩ := (act s b).mp vb
  obtain ⟨x,ux,xa⟩ := (graph r a).mp va
  obtain ⟨y,uy,yb⟩ := (graph s b).mp vb
  exact scalar_near h ab g eva evb xa yb (mn.step step)
    (speed n r s mn mr ms nr ns x y ux uy k step)

#print axioms mark_square_value
#print axioms ratio_square_value
#print axioms live_scalar_positive
#print axioms scalar_near
#print axioms scalar_fast

theorem projected_fast (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (gi : Generator Q e i) (pr : Flow.Printed Q e i U)
    (speed : Flow.FastGraph Q e U) : Flow.FastGraph Q e (Readings.Projected A U) :=
  scalar_fast h ab g (printed_real h ab g gi pr) (fun _ _ => Iff.rfl) speed

#print axioms projected_fast
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

