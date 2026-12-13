import NativeSeedUniform

/-! A grammar for the three marked constants and one incidence operation.
Each expression has a unique value. A single map evaluating all expressions
is a separate condition and is equivalent to uniform realization. -/
set_option genInjectivity false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial)
variable {X Y : Type} {Q : X → X → Prop} {e f i x y z : X}

inductive Expr where
  | zero
  | unit
  | imag
  | shift (a b : Expr)

def Expr.Value (Q : X → X → Prop) (e i : X) (t : Expr) (x : X) : Prop :=
  Expr.rec (motive:=fun _ => X → Prop) (Origin Q) (fun v => v=e) (fun v => v=i)
    (fun _ _ A B z => ∃ a b, A a ∧ B b ∧ Shift Q e a b z) t x

def Interpreter (Q : X → X → Prop) (e i : X) :=
  ∃ V : Expr → X, Origin Q (V .zero) ∧ V .unit=e ∧ V .imag=i ∧
    ∀ a b, Shift Q e (V a) (V b) (V (.shift a b))

def Machine.run (m : Machine Q e i Y) : Expr → Y
  | .zero => m.zero
  | .unit => m.one
  | .imag => m.imag
  | .shift a b => m.B (m.run a) (m.run b)

theorem Machine.interpreter (m : Machine Q e i Y) : Interpreter Q e i :=
  ⟨fun t => m.point (m.run t),m.origin,m.unit,m.direction,
    fun a b => m.valid (m.run a) (m.run b)⟩

theorem Interpreter.machine (d : Interpreter Q e i) : Nonempty (Machine Q e i Expr) := by
  obtain ⟨V,v0,v1,vi,act⟩ := d
  exact ⟨V,.shift,.zero,.unit,.imag,v0,v1,vi,act⟩

variable (h : Three Q e f i)
include h

theorem shift_exists (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ z, Shift Q e x y z ∧ ∀ w, Shift Q e x y w → w=z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have mate : ∃ a, Mate Q e y a := by
    rcases p.origin_split r ry with hy|ny
    · exact ⟨y,ry,ry,.inl ⟨hy,hy⟩⟩
    obtain ⟨a,ra,hit⟩ := p.radial_hit r t ry ny
    exact ⟨a,ry,ra,.inr hit⟩
  obtain ⟨_,m⟩ := mate
  obtain ⟨z,s⟩ := p.sum_exists ho rx m.2.1
  have v : Shift Q e x y z := ⟨_,m,(projective_plus h _ _ _).mpr s⟩
  exact ⟨z,v,fun _ w => w.unique h v⟩

theorem Expr.value (t : Expr) :
    ∃ x, Radial Q e x ∧ t.Value Q e i x ∧ ∀ y, t.Value Q e i y → y=x := by
  induction t with
  | zero =>
    obtain ⟨o,ho⟩ := h.ground.2.reflection.origin
    exact ⟨o,PencilMoves.zero_axis ho,ho,fun _ g => h.ground.2.moves.zero_unique g ho⟩
  | unit => exact ⟨e,.inl rfl,rfl,fun _ g => g⟩
  | imag => exact ⟨i,term_axis h (t:=.imag) rfl,rfl,fun _ g => g⟩
  | shift a b ha hb =>
    obtain ⟨u,ru,gu,one⟩ := ha
    obtain ⟨v,rv,gv,two⟩ := hb
    obtain ⟨w,act,single⟩ := shift_exists h ru rv
    obtain ⟨_,_,s⟩ := id act
    refine ⟨w,s.2.2.1,⟨u,v,gu,gv,act⟩,?_⟩
    rintro y ⟨_,_,g,j,k⟩
    obtain rfl := one _ g
    obtain rfl := two _ j
    exact single _ k

theorem Expr.unique {t : Expr} (a : t.Value Q e i x) (b : t.Value Q e i y) : x=y := by
  obtain ⟨_,_,_,one⟩ := t.value h
  exact (one x a).trans (one y b).symm

theorem interpreter_iff :
    Interpreter Q e i ↔ ∃ V : Expr → X, ∀ t : Expr, t.Value Q e i (V t) := by
  constructor
  · rintro ⟨V,v0,v1,vi,act⟩
    refine ⟨V,fun t => ?_⟩
    induction t with
    | zero => exact v0
    | unit => exact v1
    | imag => exact vi
    | shift a b ha hb => exact ⟨_,_,ha,hb,act a b⟩
  · rintro ⟨V,g⟩
    refine ⟨V,g .zero,g .unit,g .imag,fun a b => ?_⟩
    obtain ⟨_,_,ha,hb,s⟩ := g (.shift a b)
    obtain rfl := Expr.unique h ha (g a)
    obtain rfl := Expr.unique h hb (g b)
    exact s

theorem uniform_iff_interpreter : Uniform Q e f i ↔ Interpreter Q e i := by
  constructor
  · intro uni
    obtain ⟨m⟩ := machine h (shift_data h uni)
    exact m.interpreter
  · intro d
    obtain ⟨m⟩ := d.machine
    exact uniform_of_machine h m

#print axioms Expr
#print axioms Expr.Value
#print axioms Interpreter
#print axioms Machine.run
#print axioms Machine.interpreter
#print axioms Interpreter.machine
#print axioms shift_exists
#print axioms Expr.value
#print axioms Expr.unique
#print axioms interpreter_iff
#print axioms uniform_iff_interpreter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
