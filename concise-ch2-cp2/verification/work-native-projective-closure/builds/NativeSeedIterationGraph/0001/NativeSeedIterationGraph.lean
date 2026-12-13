import NativeSeedArithmetic
import NativeSeedPower

/-! The least graph is total along the marks for any total transition.
The reverse recursion equations require that a step cannot close a
cycle at the origin. A single test transition detects this obstruction.
All quantifiers over marks here range over points. -/
set_option genInjectivity false
set_option maxHeartbeats 3700000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial)
open Projective (Mark RecGraph RecEquations TotalStep plus times)
universe u
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}
variable {Y : Sort u} {init a b : Y} {step : X → Y → Y → Prop}
variable {R : X → Y → Prop} {allowed : Y → Prop}

def NoReturn (Q : X → X → Prop) (e : X) :=
  ∀ {x y}, Mark Q e x → plus Q e x e y → ¬ Origin Q y

theorem mark_cases (m : Mark Q e x) : Origin Q x ∨ ∃ y, Mark Q e y ∧ plus Q e y e x :=
  m.induction (fun t => Origin Q t ∨ ∃ y, Mark Q e y ∧ plus Q e y e t)
    (fun _ g => .inl g) (fun _ _ k _ s => .inr ⟨_,k,s⟩)

theorem rec_cases (g : RecGraph Q e init step x a) :
    (Origin Q x ∧ a=init) ∨ ∃ y b, RecGraph Q e init step y b ∧ plus Q e y e x ∧ step y b a :=
  g.induction (fun t v => (Origin Q t ∧ v=init) ∨
    ∃ y b, RecGraph Q e init step y b ∧ plus Q e y e t ∧ step y b v)
    (fun _ ho => .inl ⟨ho,rfl⟩) (fun _ _ _ _ p _ s k => .inr ⟨_,_,p,s,k⟩)

theorem rec_total (start : allowed init)
    (move : ∀ x, Mark Q e x → ∀ a, allowed a → ∃ b, allowed b ∧ step x a b)
    (m : Mark Q e x) : ∃ a, allowed a ∧ RecGraph Q e init step x a := by
  refine m.induction (fun t => ∃ a, allowed a ∧ RecGraph Q e init step t a)
    (fun _ ho => ⟨_,start,.zero ho⟩) ?_
  rintro x _ k ⟨a,ha,p⟩ s
  obtain ⟨_,hb,t⟩ := move x k a ha
  exact ⟨_,hb,p.next s t⟩

theorem rec_determined (sol : RecEquations Q e init step R) :
    ∀ x a, R x a ↔ RecGraph Q e init step x a := by
  intro t v
  constructor
  · intro g
    refine (sol.domain t v g).induction
      (fun x => ∀ a, R x a → RecGraph Q e init step x a) ?_ ?_ v g
    · intro o ho a p
      obtain rfl := (sol.zero o ho a).mp p
      exact .zero ho
    · intro x y m ih s b p
      obtain ⟨a,q,k⟩ := (sol.succ x y m s b).mp p
      exact (ih a q).next s k
  · exact fun g => g.induction R (fun _ ho => (sol.zero _ ho _).mpr rfl)
      (fun _ _ _ _ p ih s k => (sol.succ _ _ p.mark s _).mpr ⟨_,ih,k⟩)

theorem rec_zero (clean : NoReturn Q e) (ho : Origin Q o) :
    RecGraph Q e init step o a ↔ a=init := by
  refine ⟨fun g => ?_,fun eq => eq.symm ▸ RecGraph.zero ho⟩
  rcases rec_cases g with u|⟨_,_,p,s,_⟩
  · exact u.2
  · exact False.elim (clean p.mark s ho)

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem mark_unit : Mark Q e e := by
  obtain ⟨o,ho,ro,_⟩ := h.ring.zero
  exact (Mark.zero ho).step ((h.ring.commutative _ _ _ h.ring.one ro).1.mp
    (h.ring.identities o e ho h.ring.one).1)

theorem mark_next (m : Mark Q e x) : ∃ y, Mark Q e y ∧ plus Q e x e y := by
  obtain ⟨y,_,s,_⟩ := h.ring.plus _ _ m.radial h.ring.one
  exact ⟨y,m.step s,s⟩

theorem return_iff_opposite : NoReturn Q e ↔ ∀ a, Projective.opposite Q e e a → ¬ Mark Q e a :=
  ⟨fun clean _ ⟨_,ho,s⟩ m =>
      clean m ((h.ring.commutative _ _ _ h.ring.one m.radial).1.mp s) ho,
   fun absent {_ _} m s ho =>
      absent _ ⟨_,ho,(h.ring.commutative _ _ _ m.radial h.ring.one).1.mp s⟩ m⟩

theorem rec_succ (clean : NoReturn Q e) (m : Mark Q e x) (s : plus Q e x e y) :
    RecGraph Q e init step y b ↔ ∃ a, RecGraph Q e init step x a ∧ step x a b := by
  refine ⟨fun g => ?_,fun ⟨_,p,k⟩ => p.next s k⟩
  rcases rec_cases g with u|⟨_,_,p,t,k⟩
  · exact False.elim (clean m s u.1)
  · obtain ⟨_,_,_,one⟩ := h.ring.difference _ _ s.2.2.1 h.ring.one
    have eq := (one _ ((h.ring.commutative _ _ _ p.mark.radial h.ring.one).1.mp t)).trans
      (one _ ((h.ring.commutative _ _ _ m.radial h.ring.one).1.mp s)).symm
    exact ⟨_,eq ▸ p,eq ▸ k⟩

theorem rec_equations (clean : NoReturn Q e) :
    RecEquations Q e init step (RecGraph Q e init step) :=
  ⟨fun _ _ g => g.mark,fun _ ho _ => rec_zero clean ho,fun _ _ m s _ => h.rec_succ clean m s⟩

theorem rec_solution (clean : NoReturn Q e) :
    RecEquations Q e init step R ↔ ∀ x a, R x a ↔ RecGraph Q e init step x a := by
  refine ⟨rec_determined,fun eq => ⟨fun _ _ g => ((eq _ _).mp g).mark,
    fun _ ho _ => (eq _ _).trans (rec_zero clean ho),?_⟩⟩
  intro x y m s b
  exact (eq y b).trans ((h.rec_succ clean m s).trans
    (exists_congr fun a => and_congr (eq x a).symm Iff.rfl))

theorem rec_value (clean : NoReturn Q e) (start : allowed init)
    (move : TotalStep Q e allowed step) (m : Mark Q e x) :
    ∃ a, allowed a ∧ RecGraph Q e init step x a ∧ ∀ b, RecGraph Q e init step x b → b=a := by
  refine m.induction (fun t => ∃ a, allowed a ∧ RecGraph Q e init step t a ∧
    ∀ b, RecGraph Q e init step t b → b=a) ?_ ?_
  · exact fun _ ho => ⟨_,start,.zero ho,fun _ => (rec_zero clean ho).mp⟩
  · rintro x y k ⟨a,ha,p,one⟩ s
    obtain ⟨_,hb,t,single⟩ := move x k a ha
    refine ⟨_,hb,p.next s t,fun c g => ?_⟩
    obtain ⟨_,q,j⟩ := (h.rec_succ clean k s).mp g
    exact single c (one _ q ▸ j)

theorem recursion (clean : NoReturn Q e) (start : allowed init)
    (move : TotalStep Q e allowed step) :
    ∃ R : X → Y → Prop, RecEquations Q e init step R ∧
      (∀ x, Mark Q e x → ∃ a, allowed a ∧ R x a ∧ ∀ b, R x b → b=a) ∧
      ∀ S, RecEquations Q e init step S → ∀ x a, S x a ↔ R x a :=
  ⟨_,h.rec_equations clean,fun _ => h.rec_value clean start move,fun _ => rec_determined⟩

theorem return_iff_recursion : NoReturn Q e ↔
    ∀ v : X, ∀ action : X → X → X → Prop, ∃ R, RecEquations Q e v action R := by
  refine ⟨fun c _ _ => ⟨_,h.rec_equations c⟩,fun all {_ _} m s ho => ?_⟩
  obtain ⟨o,_,_,ne,_⟩ := h.ring.zero
  obtain ⟨_,sol⟩ := all e (fun _ _ b => b=o)
  obtain ⟨_,_,p⟩ := rec_total (allowed:=fun _ => True) (init:=e) (step:=fun _ _ b => b=o)
    trivial (fun _ _ _ _ => ⟨o,trivial,rfl⟩) m
  exact ne ((sol.zero _ ho o).mp ((rec_determined sol _ _).mpr (p.next s rfl)))

#print axioms mark_unit
#print axioms mark_next
#print axioms return_iff_opposite
#print axioms rec_succ
#print axioms rec_equations
#print axioms rec_solution
#print axioms rec_value
#print axioms recursion
#print axioms return_iff_recursion
end ReciprocalPanel
#print axioms NoReturn
#print axioms mark_cases
#print axioms rec_cases
#print axioms rec_total
#print axioms rec_determined
#print axioms rec_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
