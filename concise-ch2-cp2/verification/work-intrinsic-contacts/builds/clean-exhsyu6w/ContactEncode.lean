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

/- Retain the real numerator and the common denominator of a compiled
   expression. The output word uses just zero, unit and the shift. -/
def realExpr (c : Expr) : Expr :=
  Flow.Words.component .unit (Basis.compile c).den (Basis.compile c).re

theorem multiple_change {c : Expr} (same : ∀ x, c.Value Q e i x ↔ c.Value Q e j x)
    (n : Nat) (x : X) :
    (Flow.Words.multiple c n).Value Q e i x ↔ (Flow.Words.multiple c n).Value Q e j x := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact exists_congr fun u => exists_congr fun v => and_congr (ih u)
      (and_congr (exists_congr fun _ => exists_congr fun y =>
        and_congr Iff.rfl (and_congr (same y) Iff.rfl)) Iff.rfl)

theorem component_change (n : Nat) (m : Int) (x : X) :
    (Flow.Words.component .unit n m).Value Q e i x ↔
    (Flow.Words.component .unit n m).Value Q e j x := by
  have step {c : Expr} (same : ∀ y, c.Value Q e i y ↔ c.Value Q e j y)
      (k : Nat) (u : X) :
      (Flow.Words.mate (Flow.Words.multiple c k)).Value Q e i u ↔
      (Flow.Words.mate (Flow.Words.multiple c k)).Value Q e j u :=
    exists_congr fun _ => exists_congr fun y =>
      and_congr Iff.rfl (and_congr (multiple_change same k y) Iff.rfl)
  cases m with
  | ofNat k =>
    exact multiple_change (step (c:=Flow.Words.mate .unit) (fun _ => Iff.rfl) n.succ) k x
  | negSucc k =>
    exact multiple_change (step (c:=.unit) (fun _ => Iff.rfl) n.succ) k.succ x

theorem scaled_trace (p : Spine Q e f o) (ab : Abelian Q e f)
    (ad : Adjoint Q e f d d) (dx : Times Q e f d x y)
    (da : Times Q e f d a b) (tr : HalfTrace Q e f x a) : HalfTrace Q e f y b := by
  obtain ⟨u,t,ax,sum,double⟩ := tr
  obtain ⟨_,du⟩ := p.product ad.1 ax.1
  obtain ⟨_,dt⟩ := p.product ad.1 sum.1
  exact ⟨_,_,ad.product p ax dx (ab du),p.left_dist sum dx du dt,p.left_dist double da da dt⟩

theorem basic_real_value (p : Spine Q e f o) (anc : Anchor Q e)
    (phase : AxialPhase Q e f o i) (basic : Basis.Basic Q e f i)
    {c : Expr} (val : c.Value Q e i x) (tr : HalfTrace Q e f x a) :
    (realExpr c).Value Q e i a := by
  have ab : Abelian Q e f := fun t => basic.drawing_comm t
  obtain ⟨u,v,d,w,s,hu,hv,hd,iv,add,dx⟩ := Basis.compile_value basic val
  have md : PositiveMark Q e f d := ⟨_,hd⟩
  have ad := (conjugate_iff p anc).mp (basic.mark_conj md)
  have au := (conjugate_iff p anc).mp (basic.signed_fixed ⟨_,hu⟩)
  have av := (conjugate_iff p anc).mp (basic.signed_fixed ⟨_,hv⟩)
  have cart : Cartesian Q e f i s u v := ⟨au,av,w,iv,add⟩
  obtain ⟨b,da⟩ := p.product ad.1 (tr.fixed p).1
  have eq := (scaled_trace p ab ad dx da tr).unique p (cart.trace p ab phase)
  have one : NormGraph Q e f e e :=
    ⟨e,adjoint_conjugate p anc (adjoint_unit p),p.unit_left (.inl rfl)⟩
  obtain ⟨a',value,prod⟩ := Basis.Words.component_value basic (a:=.unit) rfl one hd hu
    (p.unit_left au.1)
  exact PencilMoves.cancel_factor p.incidence.rays (basic.mark_nonzero md) prod
    (eq ▸ da) ▸ value

theorem basic_real_iff (p : Spine Q e f o) (anc : Anchor Q e)
    (phase : AxialPhase Q e f o i) (basic : Basis.Basic Q e f i)
    (c : Expr) (a : X) :
    (realExpr c).Value Q e e a ↔ ∃ x, c.Value Q e i x ∧ HalfTrace Q e f x a := by
  have same : (realExpr c).Value Q e e a ↔ (realExpr c).Value Q e i a :=
    component_change _ _ _
  apply same.trans
  constructor
  · intro g
    obtain ⟨x,rx,ev,_⟩ := Basis.expr_value basic c
    obtain ⟨_,tr⟩ := trace_exists p rx
    have eq := Basis.expr_unique basic (basic_real_value p anc phase basic ev tr) g
    exact ⟨x,ev,eq ▸ tr⟩
  rintro ⟨_,val,tr⟩
  exact basic_real_value p anc phase basic val tr

section
variable {π : Y → X} {ae af ao ai : Y}
variable (lft : Polar.Lift Q e π) (sp : Spine Q e f o)
variable (ea : π ae=e) (fb : π af=f) (oc : π ao=o)
include lft sp ea fb

theorem lift_phase_iff (ai : Y) :
    AxialPhase (Pull Q π) ae af ao ai ↔ AxialPhase Q e f (π ao) (π ai) :=
  lft.witness fun _ => and_congr (lft.adjoint sp ea fb)
    (and_congr ((lft.times sp ea fb).trans (by rw [ea])) (lft.plus sp ea fb))

theorem lift_half_iff (x a : Y) :
    HalfTrace (Pull Q π) ae af x a ↔ HalfTrace Q e f (π x) (π a) :=
  lft.witness fun _ => lft.witness fun _ => and_congr (lft.adjoint sp ea fb)
    (and_congr (lft.plus sp ea fb) (lft.plus sp ea fb))

include oc
theorem lift_expr_iff (ri : Radial Q e (π ai)) (c : Expr) (x : Y) :
    c.Value (Pull Q π) ae ai x ↔ c.Value Q e (π ai) (π x) := by
  induction c generalizing x with
  | zero => exact lft.origin _
  | unit =>
    change x=ae ↔ π x=e
    exact ⟨fun eq => (congrArg π eq).trans ea,
      fun eq => lft.single (eq.symm ▸ (show Radial Q e e from .inl rfl)) (eq.trans ea.symm)⟩
  | imag =>
    change x=ai ↔ π x=π ai
    exact ⟨congrArg π,fun eq => (lft.single ri eq.symm).symm⟩
  | shift u v hu hv =>
    refine lft.witness fun a => lft.witness fun b => and_congr (hu a) (and_congr (hv b) ?_)
    refine lft.witness fun k => and_congr ?_ (lft.projective_plus sp ea fb oc)
    exact and_congr (lft.axis_iff ea _) (and_congr (lft.axis_iff ea _)
      (or_congr (and_congr (lft.origin _) (lft.origin _)) Iff.rfl))
end

/- The plane of flags has an actual reflection. Projection back to the
   given plane is one-to-one over the marked ray. No simultaneous choice
   of an adjoint point in each row is needed. -/
theorem real_expr_iff (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (gi : Generator Q e i) (c : Expr) (a : X) :
    (realExpr c).Value Q e e a ↔ ∃ x, c.Value Q e i x ∧ HalfTrace Q e f x a := by
  have p := h.spine
  have lft := flag_lift p
  obtain ⟨ai,rfl⟩ := lft.onto i
  obtain ⟨aa,rfl⟩ := lft.onto a
  have phase := generator_phase p h.anchor ab gi
  have ri : Radial Q e ai.point := by
    obtain ⟨_,ax,_⟩ := id phase
    exact ax.radial
  have fp := flag_spine p
  have anc := fp.step_iff.mp (flag_step p h.anchor)
  have ph : AxialPhase (FlagPlane Q e f) (east p) (north p) (center p) ai :=
    (lift_phase_iff lft p (ae:=east p) (af:=north p) (ao:=center p) rfl rfl ai).mpr phase
  have m := (planar_iff.mp (flag_drawing p h.anchor ab).plane).mobile fp.origin
  have turn := (generator_iff m).mp (phase_generator fp anc ph)
  have basic : Basis.Basic (FlagPlane Q e f) (east p) (north p) ai :=
    ⟨turn.panel,no_return fp anc,turn.turn⟩
  have project {k : Flag Q e f} := lift_expr_iff lft p (ai:=k) (ae:=east p) (af:=north p) (ao:=center p) rfl rfl rfl
  refine (project (k:=east p) (.inl rfl) (realExpr c) aa).symm.trans
    ((basic_real_iff fp anc ph basic c aa).trans ?_)
  exact lft.witness fun x => and_congr (project ri c x)
    (lift_half_iff lft p (ae:=east p) (af:=north p) rfl rfl x aa)

theorem real_reading_iff (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (gi : Generator Q e i) (c : Expr) (a : X) :
    (realExpr c).Value Q e e a ↔ ∃ x, c.Value Q e i x ∧ Readings.Reading A x a :=
  (real_expr_iff h ab gi c a).trans (exists_congr fun _ =>
    and_congr Iff.rfl (Readings.reading_iff h g).symm)

theorem printed_real (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (gi : Generator Q e i) (pr : Flow.Printed Q e i U) :
    Flow.Printed Q e e (fun t a => ∃ x, U t x ∧ Readings.Reading A x a) := by
  obtain ⟨Y,z,next,read,act⟩ := pr
  refine ⟨Y,z,next,fun y => realExpr (read y),fun t a => ?_⟩
  constructor
  · rintro ⟨x,ux,xa⟩
    obtain ⟨y,path,val⟩ := (act t x).mp ux
    exact ⟨y,path,(real_reading_iff h ab g gi (read y) a).mpr ⟨x,val,xa⟩⟩
  rintro ⟨y,path,val⟩
  obtain ⟨x,v,xa⟩ := (real_reading_iff h ab g gi (read y) a).mp val
  exact ⟨x,(act t x).mpr ⟨y,path,v⟩,xa⟩

#print axioms realExpr
#print axioms multiple_change
#print axioms component_change
#print axioms scaled_trace
#print axioms basic_real_value
#print axioms basic_real_iff
#print axioms lift_phase_iff
#print axioms lift_half_iff
#print axioms lift_expr_iff
#print axioms real_expr_iff
#print axioms real_reading_iff
#print axioms printed_real
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
