import ProbeEntry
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

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow (Ball End Later Positive)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/-- Rotate the observed values, retaining the original marked indices. -/
def Spin (Q : X → X → Prop) (e j : X) (U : X → X → Prop) (n y : X) :=
  ∃ x, U n x ∧ Projective.times Q e x j y

/-- The opposite of the imaginary mark is its mate. Multiplication by that
opposite sends the imaginary mark to the unit and preserves each shift. -/
noncomputable def spinExpr : Expr → Expr :=
  Expr.rec (motive := fun _ => Expr) .zero (.shift .zero .imag) .unit
    (fun _ _ a b => .shift a b)

variable (turn : Basis.Turning Q e f i)
include turn

theorem spin_undo (cd : Times Q e f c d e) (xc : Times Q e f x c u) :
    Times Q e f u d x := by
  obtain ⟨_,p,r,pr,_⟩ := turn.ground
  have rx := ((turn.panel.times_iff _ _ _).mpr xc).1
  have rd := ((turn.panel.times_iff _ _ _).mpr cd).2.1
  obtain ⟨_,ud⟩ := p.product_exists r pr (product_axis xc) rd
  exact (p.mul_assoc r pr turn.no_box xc cd ud (p.times_one r rx)) ▸ ud

/-- Transport a mixed product and its conjugated factor together. -/
theorem spin_product (cc : Conjugate Q e f c d) (cd : Times Q e f c d e)
    (xc : Times Q e f x c u) (yc : Times Q e f y c v)
    (cy : Conjugate Q e f y t) (xt : Times Q e f x t a) :
    ∃ w, Conjugate Q e f v w ∧ Times Q e f u w a := by
  obtain ⟨_,p,r,pr,_⟩ := turn.ground
  obtain ⟨w,cv⟩ := p.conjugate_exists r (product_axis yc)
  have td := (p.conj_times r cy cc cv).mp yc
  obtain ⟨_,uw⟩ := p.product_exists r pr (product_axis xc) cv.2.1
  have eq := p.mul_assoc r pr turn.no_box (spin_undo turn cd xc) (turn.drawing_comm td) xt uw
  exact ⟨w,cv,eq.symm ▸ uw⟩

theorem spin_zero (rc : Radial Q e c) (hx : Origin Q x) (xc : Times Q e f x c u) :
    Origin Q u := by
  have eq := turn.panel.incidence.rays.single (turn.drawing_comm (turn.times_zero rc hx)) xc
  exact eq ▸ hx

theorem spin_mate (cc : Conjugate Q e f c d) (cd : Times Q e f c d e)
    (xc : Times Q e f x c u) (yc : Times Q e f y c v)
    (mate : Mate Q e x y) : Mate Q e u v := by
  refine ⟨product_axis xc,product_axis yc,?_⟩
  rcases mate.2.2 with hz|hit
  · exact .inl ⟨spin_zero turn cc.1 hz.1 xc,spin_zero turn cc.1 hz.2 yc⟩
  obtain ⟨_,cy⟩ := turn.panel.moves.conjugate_exists turn.panel.reflection mate.2.1
  obtain ⟨a,xt,neg⟩ := (cy.2.2 x mate.1).mp hit
  obtain ⟨_,cv,uw⟩ := spin_product turn cc cd xc yc cy xt
  exact .inr ((cv.2.2 u (product_axis xc)).mpr ⟨a,uw,neg⟩)

theorem spin_shift (cc : Conjugate Q e f c d) (cd : Times Q e f c d e)
    (xc : Times Q e f x c u) (yc : Times Q e f y c v) (zc : Times Q e f z c w)
    (act : Seed.Shift Q e x y z) : Seed.Shift Q e u v w := by
  obtain ⟨_,p,r,pr,_⟩ := turn.ground
  obtain ⟨_,mate,add⟩ := act
  obtain ⟨_,kc⟩ := p.product_exists r pr mate.2.1 cc.1
  exact ⟨_,spin_mate turn cc cd yc kc mate,(turn.panel.plus_iff _ _ _).mpr
    (p.right_dist r pr turn.no_box ((turn.panel.plus_iff _ _ _).mp add) xc kc zc)⟩

theorem spin_expr (opp : Opposite Q e f i j) (a : Expr) (w : X) :
    (spinExpr a).Value Q e i w ↔ ∃ x, a.Value Q e i x ∧ Times Q e f x j w := by
  obtain ⟨_,p,r,pr,_⟩ := turn.ground
  obtain ⟨b,ci,neg,ib⟩ := turn.imag_unit
  have cj : Conjugate Q e f i j := turn.opposite_single neg opp ▸ ci
  have ij : Times Q e f i j e := turn.opposite_single neg opp ▸ ib
  have ji := turn.drawing_comm ij
  have jc := p.conj_involutive r pr turn.no_box cj
  induction a generalizing w with
  | zero =>
    constructor
    · intro hw
      exact ⟨w,hw,turn.drawing_comm (turn.times_zero jc.1 hw)⟩
    · rintro ⟨_,hx,xj⟩
      exact spin_zero turn jc.1 hx xj
  | unit =>
    obtain ⟨o,ho,sum⟩ := id opp
    have back : Opposite Q e f j i := ⟨o,ho,p.commute ho sum⟩
    have eq := reverse_imag (opposite_turning turn opp) back w
    constructor
    · intro hw
      have ewj : w=j := eq.mpr hw
      exact ⟨e,rfl,ewj.symm ▸ p.one_times jc.1⟩
    · rintro ⟨x,hx,xj⟩
      change x=e at hx
      subst x
      exact eq.mp (turn.panel.incidence.rays.single xj (p.one_times jc.1))
  | imag =>
    constructor
    · intro hw
      change w=e at hw
      exact ⟨i,rfl,hw.symm ▸ ij⟩
    · rintro ⟨x,hx,xj⟩
      change x=i at hx
      subst x
      exact turn.panel.incidence.rays.single xj ij
  | shift a b ha hb =>
    constructor
    · rintro ⟨u,v,ua,vb,act⟩
      obtain ⟨x,ax,xj⟩ := (ha u).mp ua
      obtain ⟨y,by',yj⟩ := (hb v).mp vb
      have rw' : Radial Q e w := by
        obtain ⟨_,_,add⟩ := id act
        exact add.2.2.1
      obtain ⟨z,wi⟩ := p.product_exists r pr rw' cj.1
      exact ⟨z,⟨x,y,ax,by',spin_shift turn cj ij (spin_undo turn ji xj)
        (spin_undo turn ji yj) wi act⟩,spin_undo turn ij wi⟩
    · rintro ⟨z,⟨x,y,ax,by',act⟩,zj⟩
      obtain ⟨_,mate,add⟩ := id act
      obtain ⟨u,xj⟩ := p.product_exists r pr add.1 jc.1
      obtain ⟨v,yj⟩ := p.product_exists r pr mate.1 jc.1
      exact ⟨u,v,(ha u).mpr ⟨x,ax,xj⟩,(hb v).mpr ⟨y,by',yj⟩,
        spin_shift turn jc ji xj yj zj act⟩

theorem spin_printed (opp : Opposite Q e f i j) (pr : Flow.Printed Q e i U) :
    Flow.Printed Q e i (Spin Q e j U) := by
  obtain ⟨Y,z,next,read,act⟩ := pr
  refine ⟨Y,z,next,fun k => spinExpr (read k),fun n y => ?_⟩
  constructor
  · rintro ⟨x,ux,xj⟩
    obtain ⟨k,run,v⟩ := (act n x).mp ux
    exact ⟨k,run,(spin_expr turn opp (read k) y).mpr
      ⟨x,v,(turn.panel.times_iff _ _ _).mp xj⟩⟩
  · rintro ⟨k,run,val⟩
    obtain ⟨x,v,xj⟩ := (spin_expr turn opp (read k) y).mp val
    exact ⟨x,(act n x).mpr ⟨k,run,v⟩,(turn.panel.times_iff _ _ _).mpr xj⟩

/-- The very same radial error certificate works after a unit rotation. -/
theorem spin_near (cc : Conjugate Q e f c d) (cd : Times Q e f c d e)
    (xc : Times Q e f x c u) (yc : Times Q e f y c v)
    (near : Flow.Near Q e x y k) : Flow.Near Q e u v k := by
  obtain ⟨_,p,r,pr,_⟩ := turn.ground
  obtain ⟨z,a,b,q,diff,⟨t,star,tz⟩,prod,pos,add⟩ := near
  obtain ⟨w,zc⟩ := p.product_exists r pr star.1 cc.1
  have delta := p.right_dist r pr turn.no_box ((turn.panel.minus_iff _ _ _).mp diff) yc zc xc
  obtain ⟨w',cw,ww'⟩ := spin_product turn cc cd zc zc ((turn.panel.star_iff _ _).mp star)
    (turn.drawing_comm ((turn.panel.times_iff _ _ _).mp tz))
  exact ⟨w,a,b,q,(turn.panel.minus_iff _ _ _).mpr delta,
    ⟨w',(turn.panel.star_iff _ _).mpr cw,(turn.panel.times_iff _ _ _).mpr
      (turn.drawing_comm ww')⟩,prod,pos,add⟩

theorem spin_fast (cc : Conjugate Q e f c d) (cd : Times Q e f c d e)
    (fast : Flow.FastGraph Q e U) : Flow.FastGraph Q e (Spin Q e c U) := by
  rintro n r s mn mr ms nr ns u v ⟨x,ux,xc⟩ ⟨y,uy,yc⟩ k plus
  exact spin_near turn cc cd ((turn.panel.times_iff _ _ _).mp xc)
    ((turn.panel.times_iff _ _ _).mp yc) (fast n r s mn mr ms nr ns x y ux uy k plus)

theorem spin_stream_of_opposite (opp : Opposite Q e f i j)
    (pr : Flow.Printed Q e i U) (fast : Flow.FastGraph Q e U) :
    Flow.Printed Q e i (Spin Q e j U) ∧ Flow.FastGraph Q e (Spin Q e j U) := by
  obtain ⟨b,ci,neg,ib⟩ := turn.imag_unit
  have cj : Conjugate Q e f i j := turn.opposite_single neg opp ▸ ci
  have ij : Times Q e f i j e := turn.opposite_single neg opp ▸ ib
  have jc := turn.panel.moves.conj_involutive turn.panel.reflection
    turn.panel.projection turn.no_box cj
  exact ⟨spin_printed turn opp pr,spin_fast turn jc (turn.drawing_comm ij) fast⟩

omit turn in
theorem spin_stream (h : FactorGeometry Q e f o) (_ab : Abelian Q e f)
    (_m₀ : Mobile Q e f i) (turn : Basis.Turning Q e f i) (_ai : Adjoint Q e f i j)
    (_ij : Times Q e f i j e) (s : Plus Q e f i j o)
    (pr : Flow.Printed Q e i U) (fast : Flow.FastGraph Q e U) :
    Flow.Printed Q e i (Spin Q e j U) ∧ Flow.FastGraph Q e (Spin Q e j U) :=
  spin_stream_of_opposite turn ⟨o,h.spine.origin,s⟩ pr fast

#print axioms Spin
#print axioms spinExpr
#print axioms spin_undo
#print axioms spin_product
#print axioms spin_zero
#print axioms spin_mate
#print axioms spin_shift
#print axioms spin_expr
#print axioms spin_printed
#print axioms spin_near
#print axioms spin_fast
#print axioms spin_stream_of_opposite
#print axioms spin_stream
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
