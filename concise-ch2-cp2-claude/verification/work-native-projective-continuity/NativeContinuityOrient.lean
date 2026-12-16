import NativeContinuityBounds

/-! Changing the turning rewrites the printed expressions. It leaves the
relation of points to marked indices, and all tested endpoints, untouched. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Opposite)
variable {X : Type} {Q U : X → X → Prop} {e f i j x : X}

/-- Replace the imaginary constant by its axial neighbour. -/
def reverseExpr : Expr → Expr
  | .zero => .zero
  | .unit => .unit
  | .imag => .shift .zero .imag
  | .shift a b => .shift (reverseExpr a) (reverseExpr b)

theorem reverse_imag (t : Basis.Turning Q e f i) (opp : Opposite Q e f i j) (x : X) :
    Expr.Value Q e i .imag x ↔ Expr.Value Q e j (.shift .zero .imag) x := by
  have p := t.panel
  obtain ⟨_,neg,hit⟩ := t.turn
  have ji := (p.symmetric _ _).mp (t.opposite_single neg opp ▸ hit : Q i j)
  obtain ⟨_,_,sum⟩ := (p.opposite_iff _ _).mpr opp
  constructor
  · intro eq
    change x=i at eq
    subst x
    obtain ⟨o,ho⟩ := p.incidence.origin
    exact ⟨o,j,ho,rfl,i,⟨sum.2.1,sum.1,.inr ji⟩,
      (p.plus_iff _ _ _).mpr (p.moves.commute ho (p.moves.plus_zero sum.1 ho))⟩
  · rintro ⟨o,y,ho,eq,u,mate,add⟩
    change y=j at eq
    subst y
    have ju := mate.2.2.resolve_left (fun hz => hz.1 i ji)
    obtain rfl := p.moves.radial_neighbor p.reflection p.incidence.rays mate.1 mate.2.1 sum.1 ju ji
    exact p.moves.single ho ((p.plus_iff _ _ _).mp add)
      (p.moves.commute ho (p.moves.plus_zero mate.2.1 ho))

theorem reverse_expr (t : Basis.Turning Q e f i) (opp : Opposite Q e f i j)
    (a : Expr) (x : X) : a.Value Q e i x ↔ (reverseExpr a).Value Q e j x := by
  induction a generalizing x with
  | zero => exact Iff.rfl
  | unit => exact Iff.rfl
  | imag => exact reverse_imag t opp x
  | shift a b u v =>
    exact exists_congr fun y => exists_congr fun z =>
      and_congr (u y) (and_congr (v z) Iff.rfl)

variable (t : Basis.Turning Q e f i) (t' : Basis.Turning Q e f j)
include t t'

theorem orient_printed (h : Flow.Printed Q e i U) : Flow.Printed Q e j U := by
  obtain ⟨k,opp,_⟩ := t.turn
  rcases Direction.turning_cases t opp t' with same|other
  · exact same.symm ▸ h
  subst k
  obtain ⟨Y,z,next,read,act⟩ := h
  exact ⟨Y,z,next,fun y => reverseExpr (read y),fun u x => (act u x).trans
    (exists_congr fun y => and_congr Iff.rfl (reverse_expr t opp (read y) x))⟩

theorem printed_iff : Flow.Printed Q e i U ↔ Flow.Printed Q e j U :=
  ⟨orient_printed t t',orient_printed t' t⟩

theorem run_iff : Basis.Run Q e i U x ↔ Basis.Run Q e j U x :=
  and_congr (and_congr (printed_iff t t') Iff.rfl) Iff.rfl

theorem control_iff : Basis.Control Q e i U x ↔ Basis.Control Q e j U x :=
  or_congr (run_iff t t') Iff.rfl

theorem orient_visits : Basis.Visits Q e i x ↔ Basis.Visits Q e j x :=
  exists_congr fun _ => run_iff t t'

theorem coverage_iff : Basis.Coverage Q e i ↔ Basis.Coverage Q e j :=
  ⟨fun cover x y rx ry hit =>
    (cover x y rx ry hit).imp (orient_visits t t').mp (orient_visits t t').mp,
   fun cover x y rx ry hit =>
    (cover x y rx ry hit).imp (orient_visits t t').mpr (orient_visits t t').mpr⟩

theorem finish_iff : Finish Q e i ↔ Finish Q e j :=
  ⟨fun h _ pr => h ((printed_iff t t').mpr pr),
   fun h _ pr => h ((printed_iff t t').mp pr)⟩

theorem orient_uniqueness : OneEnd Q e i ↔ OneEnd Q e j :=
  ⟨fun h _ _ _ u v => h _ _ _ ((run_iff t t').mpr u) ((run_iff t t').mpr v),
   fun h _ _ _ u v => h _ _ _ ((run_iff t t').mp u) ((run_iff t t').mp v)⟩

theorem orient_limits (l : Basis.SelectedLimits Q e f i) : Basis.SelectedLimits Q e f j := by
  refine ⟨(finish_iff t t').mp l.finish,?_⟩
  intro p pe A B C T D Z a b c r d z u v w s h k
  exact l.closed p pe ((control_iff t t').mpr u) ((control_iff t t').mpr v)
    ((control_iff t t').mpr w) ((control_iff t t').mpr s)
    ((control_iff t t').mpr h) ((control_iff t t').mpr k)

theorem orient_limits_iff : Basis.SelectedLimits Q e f i ↔ Basis.SelectedLimits Q e f j :=
  ⟨orient_limits t t',orient_limits t' t⟩

#print axioms reverse_expr
#print axioms printed_iff
#print axioms run_iff
#print axioms control_iff
#print axioms coverage_iff
#print axioms finish_iff
#print axioms orient_uniqueness
#print axioms orient_limits_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
