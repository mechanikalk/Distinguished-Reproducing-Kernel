import NativeSeedTraceExpr

/-! Finite Shift traces are data. Their mere existence is the least
site predicate containing the three constants and closed under Shift.
Every two sites admit a unique output. Supplying one operation for all
pairs of traces is equivalent to supplying a simultaneous interpreter. -/
set_option genInjectivity false
set_option maxHeartbeats 3700000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X}

inductive Trace (Q : X → X → Prop) (e i : X) : X → Type where
  | zero {o} (ho : Origin Q o) : Trace Q e i o
  | unit : Trace Q e i e
  | imag : Trace Q e i i
  | shift {x y z} (a : Trace Q e i x) (b : Trace Q e i y) (s : Shift Q e x y z) :
      Trace Q e i z

def Site (Q : X → X → Prop) (e i x : X) :=
  ∀ P : X → Prop, (∀ z, Origin Q z → P z) → P e → P i →
    (∀ x y z, P x → P y → Shift Q e x y z → P z) → P x

def TracedShift (Q : X → X → Prop) (e i : X) :=
  ∃ B : (Σ x, Trace Q e i x) → (Σ x, Trace Q e i x) → X,
    ∀ a b, Shift Q e a.1 b.1 (B a b)

def Trace.expr : {x : X} → Trace Q e i x → Expr
  | _,.zero _ => .zero
  | _,.unit => .unit
  | _,.imag => .imag
  | _,.shift a b _ => .shift a.expr b.expr

theorem Trace.value (t : Trace Q e i x) : t.expr.Value Q e i x := by
  induction t with
  | zero ho => exact ho
  | unit => exact rfl
  | imag => exact rfl
  | shift _ _ s a b => exact ⟨_,_,a,b,s⟩

theorem Trace.site (t : Trace Q e i x) : Site Q e i x := by
  intro P start one imag step
  induction t with
  | zero ho => exact start _ ho
  | unit => exact one
  | imag => exact imag
  | shift _ _ s a b => exact step _ _ _ a b s

theorem Site.next (a : Site Q e i x) (b : Site Q e i y) (s : Shift Q e x y z) :
    Site Q e i z :=
  fun P start one imag step => step _ _ _ (a P start one imag step) (b P start one imag step) s

theorem site_iff : Site Q e i x ↔ Nonempty (Trace Q e i x) :=
  ⟨fun g => g (fun t => Nonempty (Trace Q e i t)) (fun _ ho => ⟨.zero ho⟩)
    ⟨.unit⟩ ⟨.imag⟩ (fun _ _ _ ⟨a⟩ ⟨b⟩ s => ⟨.shift a b s⟩),fun ⟨t⟩ => t.site⟩

theorem site_iff_expr : Site Q e i x ↔ ∃ t : Expr, t.Value Q e i x := by
  constructor
  · intro g
    obtain ⟨t⟩ := site_iff.mp g
    exact ⟨_,t.value⟩
  · rintro ⟨t,g⟩
    induction t generalizing x with
    | zero => exact (Trace.zero g).site
    | unit => exact (show x=e from g).symm ▸ Trace.unit.site
    | imag => exact (show x=i from g).symm ▸ Trace.imag.site
    | shift _ _ ih jh =>
      obtain ⟨_,_,a,b,s⟩ := g
      exact (ih a).next (jh b) s

variable (h : Three Q e f i)
include h

theorem Site.radial (a : Site Q e i x) : Radial Q e x :=
  a (Radial Q e) (fun _ ho => PencilMoves.zero_axis ho) (.inl rfl)
    (term_axis h (t:=.imag) rfl) (fun _ _ _ _ _ ⟨_,_,s⟩ => s.2.2.1)

theorem Site.output (a : Site Q e i x) (b : Site Q e i y) :
    ∃ z, Site Q e i z ∧ Shift Q e x y z ∧ ∀ w, Shift Q e x y w → w=z := by
  obtain ⟨_,s,u⟩ := shift_exists h (a.radial h) (b.radial h)
  exact ⟨_,a.next b s,s,u⟩

theorem traced_iff_interpreter : TracedShift Q e i ↔ Interpreter Q e i := by
  constructor
  · rintro ⟨B,act⟩
    obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
    let m : Machine Q e i (Σ x, Trace Q e i x) :=
      ⟨Sigma.fst,fun a b => ⟨B a b,.shift a.2 b.2 (act a b)⟩,⟨o,.zero ho⟩,
        ⟨e,.unit⟩,⟨i,.imag⟩,ho,rfl,rfl,act⟩
    exact m.interpreter
  · intro d
    obtain ⟨V,g⟩ := (interpreter_iff h).mp d
    refine ⟨fun a b => V (.shift a.2.expr b.2.expr),?_⟩
    intro a b
    obtain ⟨_,_,ha,hb,s⟩ := g (.shift a.2.expr b.2.expr)
    obtain rfl := Expr.unique h ha a.2.value
    obtain rfl := Expr.unique h hb b.2.value
    exact s

theorem uniform_iff_traced : Uniform Q e f i ↔ TracedShift Q e i :=
  (uniform_iff_interpreter h).trans (traced_iff_interpreter h).symm

theorem uniform_of_site_map
    (act : ∃ B : {x // Site Q e i x} → {x // Site Q e i x} → X,
      ∀ a b, Shift Q e a.val b.val (B a b)) : Uniform Q e f i := by
  obtain ⟨B,g⟩ := act
  exact (uniform_iff_traced h).mpr ⟨fun a b => B ⟨_,a.2.site⟩ ⟨_,b.2.site⟩,
    fun a b => g ⟨_,a.2.site⟩ ⟨_,b.2.site⟩⟩

#print axioms Trace
#print axioms Site
#print axioms TracedShift
#print axioms Trace.expr
#print axioms Trace.value
#print axioms Trace.site
#print axioms Site.next
#print axioms site_iff
#print axioms site_iff_expr
#print axioms Site.radial
#print axioms Site.output
#print axioms traced_iff_interpreter
#print axioms uniform_iff_traced
#print axioms uniform_of_site_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
