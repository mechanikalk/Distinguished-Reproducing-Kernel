import NativeFrameSolution

/-! Recursion and exponents along the unit steps of pointed incidence.
The definitions and induction rules take no external number index.
The final comparison identifies a numbered drawing with its power. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective
open NativeIncidencePlane (Origin Radial Numeral)
universe u
variable {X : Type} {Q : X → X → Prop} {e f i base o x y z w v t : X}
variable {Y : Sort u} {a b init : Y}
variable {R : X → Y → Prop} {allowed : Y → Prop}

def Mark (Q : X → X → Prop) (e x : X) :=
  ∀ S : X → Prop, (∀ o, Origin Q o → S o) →
    (∀ a b, S a → plus Q e a e b → S b) → S x

def RecGraph (Q : X → X → Prop) (e : X) (init : Y) (step : X → Y → Y → Prop)
    (x : X) (a : Y) :=
  ∀ R : X → Y → Prop, (∀ o, Origin Q o → R o init) →
    (∀ x y a b, R x a → plus Q e x e y → step x a b → R y b) → R x a

structure RecEquations (Q : X → X → Prop) (e : X) (init : Y) (step : X → Y → Y → Prop)
    (R : X → Y → Prop) : Prop where
  domain : ∀ x a, R x a → Mark Q e x
  zero : ∀ o, Origin Q o → ∀ a, R o a ↔ a=init
  succ : ∀ x y, Mark Q e x → plus Q e x e y → ∀ b, R y b ↔ ∃ a, R x a ∧ step x a b

def TotalStep (Q : X → X → Prop) (e : X) (allowed : Y → Prop) (step : X → Y → Y → Prop) :=
  ∀ x, Mark Q e x → ∀ a, allowed a → ∃ b, allowed b ∧ step x a b ∧ ∀ c, step x a c → c=b

def exponent (Q : X → X → Prop) (e base x z : X) :=
  Radial Q e base ∧ RecGraph Q e e (fun _ a b => times Q e a base b) x z

theorem Mark.zero (ho : Origin Q o) : Mark Q e o := fun _ start _ => start _ ho

theorem Mark.step (m : Mark Q e x) (s : plus Q e x e y) : Mark Q e y :=
  fun S start next => next _ _ (m S start next) s

theorem Mark.induction (m : Mark Q e x) (P : X → Prop)
    (start : ∀ o, Origin Q o → P o)
    (next : ∀ x y, Mark Q e x → P x → plus Q e x e y → P y) : P x :=
  (m (fun a => Mark Q e a ∧ P a) (fun _ g => ⟨Mark.zero g,start _ g⟩)
    (fun _ _ g s => ⟨g.1.step s,next _ _ g.1 g.2 s⟩)).2

theorem Mark.radial (m : Mark Q e x) : Radial Q e x :=
  m (Radial Q e) (fun _ g => PencilMoves.zero_axis g) (fun _ _ _ s => s.2.2.1)

variable {step : X → Y → Y → Prop}

theorem RecGraph.zero (ho : Origin Q o) : RecGraph Q e init step o init :=
  fun _ start _ => start _ ho

theorem RecGraph.next (g : RecGraph Q e init step x a)
    (s : plus Q e x e y) (k : step x a b) : RecGraph Q e init step y b :=
  fun S start next => next _ _ _ _ (g S start next) s k

theorem RecGraph.mark (g : RecGraph Q e init step x a) : Mark Q e x :=
  g (fun t _ => Mark Q e t) (fun _ h => Mark.zero h) (fun _ _ _ _ m s _ => m.step s)

theorem RecGraph.induction (g : RecGraph Q e init step x a) (P : X → Y → Prop)
    (start : ∀ o, Origin Q o → P o init)
    (next : ∀ x y a b, RecGraph Q e init step x a → P x a → plus Q e x e y →
      step x a b → P y b) : P x a :=
  (g (fun t b => RecGraph Q e init step t b ∧ P t b)
    (fun _ h => ⟨RecGraph.zero h,start _ h⟩)
    (fun _ _ _ _ g s k => ⟨g.1.next s k,next _ _ _ _ g.1 g.2 s k⟩)).2

theorem exponent_induction (g : exponent Q e base x z) (P : X → X → Prop)
    (start : ∀ o, Origin Q o → P o e)
    (next : ∀ x y a b, exponent Q e base x a → P x a → plus Q e x e y →
      times Q e a base b → P y b) : P x z :=
  g.2.induction P start (fun _ _ _ _ p => next _ _ _ _ ⟨g.1,p⟩)

variable (h : Three Q e f i)
include h

theorem mark_iff (x : X) : Mark Q e x ↔ Axis.Mark Q e f x :=
  ⟨fun m S init act => m S init (fun _ _ g s => act _ _ g ((projective_plus h _ _ _).mp s)),
   fun m S init act => m S init (fun _ _ g s => act _ _ g ((projective_plus h _ _ _).mpr s))⟩

private theorem frame : Axis.Frame Q e f i := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  refine ⟨h.no_box,p,r,pr,?_⟩
  intro x y m s
  obtain ⟨n,g⟩ := m.numeral
  exact h.mark_nonzero ⟨n,x,g,s⟩

theorem RecGraph.compare {move : X → Y → Y → Prop} (eq : ∀ t a b, step t a b ↔ move t a b) :
    RecGraph Q e init step x a ↔ Axis.RecGraph Q e f init move x a :=
  ⟨fun g S start next => g S start (fun _ _ _ _ p s k =>
    next _ _ _ _ p ((projective_plus h _ _ _).mp s) ((eq _ _ _).mp k)),
   fun g S start next => g S start (fun _ _ _ _ p s k =>
    next _ _ _ _ p ((projective_plus h _ _ _).mpr s) ((eq _ _ _).mpr k))⟩

theorem RecGraph.solution_iff :
    RecEquations Q e init step R ↔ ∀ x a, R x a ↔ RecGraph Q e init step x a := by
  have same : RecEquations Q e init step R ↔ Axis.Equations Q e f init step R :=
    ⟨fun g => ⟨fun _ _ v => (mark_iff h _).mp (g.domain _ _ v),g.zero,
      fun _ _ m s => g.succ _ _ ((mark_iff h _).mpr m) ((projective_plus h _ _ _).mpr s)⟩,
     fun g => ⟨fun _ _ v => (mark_iff h _).mpr (g.domain _ _ v),g.zero,
      fun _ _ m s => g.next _ _ ((mark_iff h _).mp m) ((projective_plus h _ _ _).mp s)⟩⟩
  apply (same.trans (Axis.RecGraph.solution_iff (frame h))).trans
  have eq (x : X) (a : Y) : RecGraph Q e init step x a ↔ Axis.RecGraph Q e f init step x a :=
    compare h (fun _ _ _ => Iff.rfl)
  exact ⟨fun d x a => (d x a).trans (eq x a).symm,fun d x a => (d x a).trans (eq x a)⟩

theorem RecGraph.equations : RecEquations Q e init step (RecGraph Q e init step) :=
  (solution_iff h).mpr fun _ _ => Iff.rfl

theorem RecGraph.value (start : allowed init) (move : TotalStep Q e allowed step)
    (m : Mark Q e x) : ∃ a, allowed a ∧ RecGraph Q e init step x a ∧
      ∀ b, RecGraph Q e init step x b → b=a := by
  obtain ⟨v,av,g,one⟩ := Axis.RecGraph.value (frame h) (step:=step) start
    (fun _ k => move _ ((mark_iff h _).mpr k)) ((mark_iff h _).mp m)
  exact ⟨v,av,(compare h (fun _ _ _ => Iff.rfl)).mpr g,
    fun _ t => one _ ((compare h (fun _ _ _ => Iff.rfl)).mp t)⟩

theorem RecGraph.recursion (start : allowed init) (move : TotalStep Q e allowed step) :
    ∃ R : X → Y → Prop, RecEquations Q e init step R ∧
      (∀ x, Mark Q e x → ∃ a, allowed a ∧ R x a ∧ ∀ b, R x b → b=a) ∧
      ∀ S, RecEquations Q e init step S → ∀ x a, S x a ↔ R x a :=
  ⟨_,equations h,fun _ => value h start move,fun _ => (solution_iff h).mp⟩

theorem exponent_iff (base x z : X) : exponent Q e base x z ↔ Axis.MarkPower Q e f base x z :=
  and_congr Iff.rfl (RecGraph.compare h (fun _ a b => projective_times h a base b))

theorem exponent_equations (rb : Radial Q e base) :
    RecEquations Q e e (fun _ a b => times Q e a base b) (exponent Q e base) :=
  (RecGraph.solution_iff h).mpr fun _ _ => ⟨And.right,fun g => ⟨rb,g⟩⟩

theorem exponent_zero (ho : Origin Q o) :
    exponent Q e base o z ↔ Radial Q e base ∧ z=e :=
  and_congr Iff.rfl ((RecGraph.equations h).zero _ ho _)

theorem exponent_succ (m : Mark Q e x) (s : plus Q e x e y) :
    exponent Q e base y z ↔ ∃ w, exponent Q e base x w ∧ times Q e w base z :=
  ⟨fun g => ((exponent_equations h g.1).succ _ _ m s _).mp g,
    fun ⟨_,g,k⟩ => ⟨g.1,g.2.next s k⟩⟩

theorem exponent_value (rb : Radial Q e base) (m : Mark Q e x) :
    AxisValue Q e (exponent Q e base x) := by
  obtain ⟨w,rw,g,one⟩ := Axis.MarkPower.value (frame h) rb ((mark_iff h _).mp m)
  exact ⟨w,rw,(exponent_iff h _ _ _).mpr g,
    fun _ k => one _ ((exponent_iff h _ _ _).mp k)⟩

theorem exponent_add (gx : exponent Q e base x v) (gy : exponent Q e base y w)
    (s : plus Q e x y z) (mul : times Q e v w t) : exponent Q e base z t :=
  (exponent_iff h _ _ _).mpr (Axis.MarkPower.add (frame h) ((exponent_iff h _ _ _).mp gx)
    ((exponent_iff h _ _ _).mp gy) ((projective_plus h _ _ _).mp s) ((projective_times h _ _ _).mp mul))

theorem exponent_at {n : Nat} (key : Numeral Q e f n x) (base z : X) :
    exponent Q e base x z ↔ power Q e base n z := by
  refine Nat.rec (motive := fun m => ∀ x, Numeral Q e f m x → ∀ z,
    exponent Q e base x z ↔ power Q e base m z)
    (fun _ ho _ => exponent_zero h ho) ?_ n x key z
  rintro m ih _ ⟨a,g,s⟩ u
  have ma := (mark_iff h a).mpr (Axis.Mark.of_numeral (n:=m) g)
  exact (exponent_succ h ma ((projective_plus h _ _ _).mpr s)).trans
    (exists_congr fun w => and_congr (ih a g w) Iff.rfl)

#print axioms Mark
#print axioms RecGraph
#print axioms RecEquations
#print axioms TotalStep
#print axioms exponent
#print axioms Mark.zero
#print axioms Mark.step
#print axioms Mark.induction
#print axioms Mark.radial
#print axioms RecGraph.zero
#print axioms RecGraph.next
#print axioms RecGraph.mark
#print axioms RecGraph.induction
#print axioms exponent_induction
#print axioms mark_iff
#print axioms RecGraph.compare
#print axioms RecGraph.solution_iff
#print axioms RecGraph.equations
#print axioms RecGraph.value
#print axioms RecGraph.recursion
#print axioms exponent_iff
#print axioms exponent_equations
#print axioms exponent_zero
#print axioms exponent_succ
#print axioms exponent_value
#print axioms exponent_add
#print axioms exponent_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective
